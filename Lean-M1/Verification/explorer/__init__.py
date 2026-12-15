"""Generate the M1 dependency views inside the status lock."""
import csv
from graphlib import TopologicalSorter
import json
from pathlib import Path
import re

from premises import ICONS

HERE = Path(__file__).resolve().parent
PAGE = Path('dependencies.html')


def fpt_map(checked, files):
    """The graph and progress table share one reviewed scope per milestone."""
    nodes = []
    with (HERE / 'fpt.tsv').open(encoding='utf-8') as src:
        for r in csv.DictReader(src, delimiter='\t'):
            k, module = r['key'], r['module']
            if not k.isalnum() or r['state'] not in ICONS:
                raise ValueError('Malformed FPT row ' + k)
            if bool(module) != bool(r['declaration']) or bool(module) != (r['state'] != 'open'):
                raise ValueError('Review FPT evidence for ' + k)
            if not re.fullmatch(r'[0-9]+_[a-z]+/[0-9]+_[a-z]+', r['pp']):
                raise ValueError('Invalid M1 section identifier for ' + k)
            n = dict(id=k, t=r['title'], g=r['library'], text=r['scope'],
                     s=r['state'] if checked(module) else 'open',
                     deps=r['depends'].split(',') if r['depends'] else [])
            if module in files:
                n.update(module=module, decl=r['declaration'])
            nodes.append(n)
    validate('FPT', nodes)
    if {n['id'] for n in nodes} - {p for n in nodes for p in n['deps']} != {'Main'}:
        raise ValueError('The FPT map must lead to Main')
    return nodes


def table(name):
    with Path('Verification', name + '.tsv').open(encoding='utf-8') as src:
        return list(csv.DictReader(src, delimiter='\t'))


def validate(name, entries):
    deps = {node['id']: node['deps'] for node in entries}
    if len(deps) != len(entries):
        raise ValueError(f'Duplicate node in {name}')
    for item in entries:
        if item['s'] not in ICONS:
            raise ValueError(f'Unknown status for {item["id"]}')
        if set(item['deps']) - deps.keys():
            raise ValueError(f'Unknown dependency of {item["id"]} in {name}')
        if len(set(item['deps'])) != len(item['deps']):
            raise ValueError(f'Duplicate edge to {item["id"]} in {name}')
    TopologicalSorter(deps).prepare()


def quartic_map(premises):
    """Retain the quartic evidence independently of the FPT milestones."""
    nodes = []
    with (HERE / 'quartic.tsv').open(encoding='utf-8') as stream:
        for row in csv.DictReader(stream, delimiter='\t'):
            key = row['key']
            nodes.append(dict(id=key, t=row['title'], g=row['library'], ref=key,
                              s=premises.state[key],
                              deps=row['depends'].split(',') if row['depends'] else []))
    validate('quartic', nodes)
    used = {v for n in nodes for v in n['deps']}
    terminal = {n['id'] for n in nodes} - used
    if terminal != {'QuarticWindow'}:
        raise ValueError(f'Unexpected terminal steps in the quartic route: {terminal}')
    return nodes


def collect(proof, premises, files, imports, checked):
    """Keep conceptual arrows, outstanding premises and file imports distinct."""
    service = {}
    for row in table('services'):
        service.setdefault(row['interface'], []).append({
            'type': row['Lean type'], 'plan': row['discharge plan']})
    obligations = {}
    for r in premises.rows:
        k = r['key']
        node = dict(id=k, t=r['target'], g=r['track'], s=premises.state[k],
                    deps=r['requires'].split(',') if r['requires'] else [],
                    text=r['scope'])
        if r['module']:
            node.update(module=r['module'], decl=r['declaration'])
        if k in service:
            node['services'] = service[k]
        obligations[k] = node
    conditional = set(premises.conditional)
    conditional.update(n.get('module') for n in proof if n['s'] == 'conditional')
    sources = []
    for m, src in files.items():
        flag = ('open' if not checked(m) else
                'conditional' if m in conditional else 'closed')
        sources.append(dict(id=m, g=m.split('.')[0], s=flag,
                            deps=list(dict.fromkeys(imports[m])), file=src.as_posix()))
    # A new module can be saved before another author publishes its dependency.
    # Keep the edge visible, with no file link or checked status for the target.
    # The build still requires a real source, and the importer remains open.
    pending = {d for deps in imports.values() for d in deps if d not in files}
    for m in sorted(pending):
        if checked(m):
            raise ValueError(f'Missing source for checked module {m}')
        sources.append(dict(id=m, g=m.split('.')[0], s='open', deps=[],
                            text='Imported source not present at this refresh.'))
    data = dict(quartic=quartic_map(premises), proof=proof,
                obligations=list(obligations.values()), imports=sources)
    for name, nodes in data.items():
        validate(name, nodes)
    # A missing file during editing remains an open obligation, never a live link.
    for node in data['obligations']:
        if node.get('module') and node['module'] not in files:
            if node['s'] != 'open':
                raise ValueError('Verified evidence without a source')
            node.pop('module')
    return data


def render(proof, premises, files, imports, checked, now):
    data = collect(proof, premises, files, imports, checked)
    data['stamp'] = now
    raw = json.dumps(data, ensure_ascii=False, separators=(',', ':'))
    # Never allow a module title or a note to end the non-executable JSON block.
    raw = raw.replace('&', r'\u0026').replace('<', r'\u003c').replace('>', r'\u003e')
    html = (HERE / 'page.html').read_text(encoding='utf-8')
    for mark, file in [('STYLE', 'style.css'), ('LAYOUT', 'layout.js'), ('APP', 'app.js'),
                       ('DATA', None)]:
        tag = f'<!-- {mark} -->'
        if html.count(tag) != 1:
            raise ValueError(f'Missing or ambiguous slot for {mark}')
        html = html.replace(tag, (HERE / file).read_text(encoding='utf-8') if file else raw)
    return html


def publish(html):
    if PAGE.exists() and PAGE.read_text(encoding='utf-8') == html:
        return
    tmp = Path('.lake/dependencies.tmp')
    tmp.write_text(html, encoding='utf-8')
    if PAGE.exists():
        tmp.chmod(PAGE.stat().st_mode & 0o777)
    tmp.replace(PAGE)
