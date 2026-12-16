"""Generate the four views of the Lean dependency graph inside the status lock."""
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
    evidence = set()
    inputs = set()
    with (HERE / 'fpt.tsv').open(encoding='utf-8') as src:
        for r in csv.DictReader(src, delimiter='\t'):
            k, module = r['key'], r['module']
            if not k.isalnum() or r['state'] not in ICONS:
                raise ValueError('Malformed FPT row ' + k)
            if bool(module) != bool(r['declaration']) or bool(module) != (r['state'] != 'open'):
                raise ValueError('Review FPT evidence for ' + k)
            if not re.fullmatch(r'[1-9][0-9]*_[a-z]+/[0-9]+_[a-z]+', r['pp']):
                raise ValueError('Invalid PP path for ' + k)
            n = dict(id=k, t=r['title'], g=r['library'], text=r['scope'], pp=r['pp'],
                     s=r['state'] if checked(module) else 'open',
                     deps=r['depends'].split(',') if r['depends'] else [])
            if not module:
                inputs.add(k)
            elif r['declaration'] in evidence or module.split('.')[0] != r['library']:
                raise ValueError('Review FPT declaration or library for ' + k)
            else:
                evidence.add(r['declaration'])
            if module in files:
                n.update(module=module, decl=r['declaration'])
            nodes.append(n)
    validate('FPT', nodes)
    if inputs != {'ExplicitCFSG'}:
        raise ValueError('The M1 proof map has one explicit hypothesis')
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
        if not item['id'] or not item['g'] or not item.get('t', item['id']):
            raise ValueError(f'Missing label in {name}')
        if item['s'] not in ICONS:
            raise ValueError(f'Unknown status for {item["id"]}')
        if set(item['deps']) - deps.keys():
            raise ValueError(f'Unknown dependency of {item["id"]} in {name}')
        if len(set(item['deps'])) != len(item['deps']):
            raise ValueError(f'Duplicate edge to {item["id"]} in {name}')
    TopologicalSorter(deps).prepare()


def prerequisites(nodes, key):
    """Take one result and all of its inputs. Alternate proofs remain separate."""
    by_key = {n['id']: n for n in nodes}
    used, todo = set(), [key]
    while todo:
        name = todo.pop()
        if name not in used:
            used.add(name)
            todo.extend(by_key[name]['deps'])
    return [n for n in nodes if n['id'] in used]


def quartic_map(premises):
    nodes = []
    with (HERE / 'quartic.tsv').open(encoding='utf-8') as stream:
        for row in csv.DictReader(stream, delimiter='\t'):
            key = row['key']
            evidence = premises.review[key]
            if evidence['module'] and evidence['module'].split('.')[0] != row['library']:
                raise ValueError(f'Wrong library for {key}')
            nodes.append(dict(id=key, t=row['title'], g=row['library'], ref=key,
                              s=premises.state[key],
                              deps=row['depends'].split(',') if row['depends'] else []))
    validate('quartic', nodes)
    used = {v for n in nodes for v in n['deps']}
    terminal = {n['id'] for n in nodes} - used
    if terminal != {'QuarticMain', 'QuarticRun', 'QuarticCatalogueRun',
                    'QuarticWindow', 'QuarticAssembly'}:
        raise ValueError(f'Unexpected terminal steps in the quartic route: {terminal}')

    # Test the reviewed assumptions even when every build product is stale.
    # The two proofs apply the same factor theorem to different arguments.
    for endpoint in ('QuarticMain', 'QuarticRun', 'QuarticCatalogueRun'):
        route = prerequisites(nodes, endpoint)
        expected = ({'CatalogueFinite', 'CatalogueSporadic', 'CatalogueOuter'}
                    if endpoint == 'QuarticCatalogueRun' else {'ExplicitCFSG'})
        inputs = set()
        for n in route:
            r = premises.review[n['id']]
            if r['state'] == 'open':
                inputs.add(n['id'])
            if r['state'] == 'conditional' and set(n['deps']) != set(r['requires'].split(',')):
                raise ValueError(f'Proof map and premise register disagree on {n["id"]}')
        if inputs != expected:
            raise ValueError(f'Unexpected inputs for {endpoint}: {inputs}')
    return nodes


def link_evidence(obligations, proof, files):
    """Attach source and audit links to the claims they actually check."""
    active = set(Path('Verification/active-audits.txt').read_text().splitlines())
    anchors = {r['anchor'] for r in table('pp')}

    fpt = {n['id']: n for n in proof}

    def audits(keys, file, label, register=obligations):
        path = f'Verification/{file}.lean'
        if path not in active or not Path(path).is_file():
            raise ValueError(f'Missing active audit {path}')
        for k in keys.split():
            register[k].setdefault('links', []).append([path, label])

    def outline(keys, anchor):
        if anchor not in anchors:
            raise ValueError(f'Unknown proof outline anchor {anchor}')
        for k in keys.split():
            obligations[k]['outline'] = anchor

    # These are related topics in the paper. Its degree dependence is stronger.
    outline('QuarticSpec QuarticNormalize', '1_model/1_target::def::uniform')
    outline('QuarticMain QuarticExplicit QuarticRun', '12_graph/1_main::thm::main')
    outline('QuarticWindow', '12_graph/1_main::cor::window')

    audits('Model Main', 'FPTAudit', 'Expanded FPT statement', fpt)
    audits('Catalog ExplicitCFSG', 'CFSGAudit', 'Expanded classification hypothesis', fpt)
    audits('Factors', 'FactorAudit', 'Factor condition and estimates', fpt)
    audits('ExplicitCFSG QuarticMain', 'CFSGAudit', 'Expanded classification hypothesis')
    audits('QuarticFactorSpec QuarticFactors QuarticFactorBound', 'FactorAudit',
           'Factor condition and local estimates')
    audits('CatalogueFinite CatalogueSporadic CatalogueOuter QuarticBlueprint',
           'BlueprintAudit', 'Three inputs and their local comparisons')
    audits('QuarticImplementation QuarticReady', 'CFSGCostAudit', 'Installed routines and prices')
    audits('QuarticInstalled QuarticModelsOnly QuarticNormalize QuarticExplicit',
           'QuarticOfCFSGAudit', 'Quartic rate under GI.CFSG')
    audits('QuarticEvaluator QuarticEquivalence', 'QuarticEvaluatorAudit', 'Evaluator equivalence')
    audits('QuarticMain QuarticRun QuarticCatalogue QuarticCatalogueRun',
           'JointCatalogueAudit', 'One program for both statements')
    audits('QuarticCatalogueBound QuarticCatalogue QuarticCatalogueRun',
           'QuarticCatalogueAudit', 'Exact catalogue hypotheses and conclusion')
    audits('QuarticWindow QuarticSpec', 'QuarticPublicAudit', 'Uniform bound and degree window')

    # Only link to local sources when the file is present at this refresh.
    for target, module, label in [
        (fpt['ExplicitCFSG'], 'GITheory.FPT.Classification', 'Definition of GI.CFSG'),
        (obligations['ExplicitCFSG'], 'GITheory.FPT.Classification', 'Definition of GI.CFSG'),
        (obligations['CatalogueChevalley'], 'GITheory.Group.Classification.Bridge.Geck.Group',
         'Coordinate equivalence'),
        (obligations['CatalogueChevalley'], 'GITheory.Group.Classification.Bridge.Geck.Diagram',
         'Diagram maps'),
    ]:
        if module in files:
            target.setdefault('links', []).append([files[module].as_posix(), label])

    # These jumps only navigate between views. They never enter the proof edges.
    for key, other in [('QuarticImplementation', ['Rows', 'Equations', 'Extra']),
                       ('QuarticInstalled', ['Run', 'PrimitivePort', 'VectorRoutines'])]:
        if set(other) - fpt.keys():
            raise ValueError(f'Missing implementation link for {key}')
        obligations[key]['support'] = other


def collect(proof, premises, files, imports, checked):
    """Keep conceptual arrows, outstanding premises and file imports distinct."""
    service = {}
    for row in premises.services:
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
    proof = [n.copy() for n in proof]
    link_evidence(obligations, proof, files)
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
