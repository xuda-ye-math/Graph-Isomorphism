"""The current Lean proof and the actual import closure of its source modules."""

import csv
import json
from pathlib import Path
import re
from graphlib import TopologicalSorter

HERE = Path(__file__).resolve().parent
PAGE = Path('dependencies.html')


def current_map(checked, files):
    """The conceptual arrows are reviewed separately from Lean imports."""
    with (HERE / 'current.tsv').open(encoding='utf-8') as fh:
        rows = list(csv.DictReader(fh, delimiter='\t'))
    nodes = {}
    for row in rows:
        key = row['key']
        status = row['state']
        source = row['module']
        declaration = row['declaration']
        pp = 'Pseudo-Proofs/' + row['pp'] + '.md'
        if key in nodes or not key.isalnum():
            raise ValueError('Duplicate or invalid key ' + key)
        if status not in ('open', 'conditional', 'closed', 'hypothesis'):
            raise ValueError('Invalid status ' + key)
        if bool(source) != bool(declaration) or (not source and status != 'open'):
            raise ValueError('Check declaration of ' + key)
        if source and (source not in files or source.split('.')[0] != row['library']):
            raise ValueError('Missing source or library mismatch for ' + source)
        if not Path(pp).is_file():
            raise ValueError('Missing outline ' + pp)
        if status in ('closed', 'conditional') and not checked(source):
            status = 'stale'
        parents = list(filter(None, row['depends'].split(',')))
        if len(set(parents)) != len(parents):
            raise ValueError('Duplicate arrow to ' + key)
        nodes[key] = dict(id=key, title=row['title'], g=row['library'], deps=parents,
                          s=status, module=source, decl=declaration, pp=pp, text=row['scope'])
    graph = {key: n['deps'] for key, n in nodes.items()}
    all_inputs = {p for parents in graph.values() for p in parents}
    if all_inputs - graph.keys() or graph.keys() - all_inputs != {'Main'}:
        raise ValueError('Every step must lead to Main using known prerequisites')
    if {k for k in graph if nodes[k]['s'] == 'hypothesis'} != {'Classification'}:
        raise ValueError('Only the classification can be an external hypothesis')
    for key in TopologicalSorter(graph).static_order():
        if nodes[key]['s'] in ('closed', 'conditional') and any(
                nodes[d]['s'] in ('open', 'stale') for d in graph[key]):
            nodes[key]['s'] = 'stale'
    return nodes


def source_map(nodes, files, imports, checked):
    """Keep pending components while the endpoint is being installed.

    Only a reviewed endpoint can replace the set of working roots. Foundational
    modules also remain reachable through their cards. Files retained merely
    for older theorems are absent unless actually imported.
    """
    roots = {n['module'] for n in nodes.values() if n['module']}
    if nodes['Main']['s'] not in {'closed', 'conditional'}:
        roots.update(k for k in files if 'SingleExponential' in k.split('.'))
    sources = {}
    todo = list(roots)
    while todo:
        k = todo.pop()
        if k in sources:
            continue
        if k not in files:
            raise ValueError('Missing imported source ' + k)
        deps = list(dict.fromkeys(imports[k]))
        sources[k] = [files[k].as_posix(), checked(k), deps]
        todo.extend(deps)
    return dict(sorted(sources.items()))


def render(nodes, sources, now):
    def read(name):
        return (HERE / name).read_text(encoding='utf-8')
    data = json.dumps(dict(proof=nodes, modules=sources, updated=now),
                      separators=(',', ':'), ensure_ascii=False).replace('<', r'\u003c')
    html = read('page.html')
    for tag, value in [('/*STYLE*/', read('style.css')),
                       ('/*CONTROLS*/', read('layout.js') + '\n' + read('app.js')),
                       ('<!--INDEX-->', data)]:
        if html.count(tag) != 1:
            raise ValueError('Missing or repeated template field ' + tag)
        html = html.replace(tag, value)
    return html


def publish(html):
    if PAGE.exists() and PAGE.read_text(encoding='utf-8') == html:
        return
    temp = Path('.lake/dependencies.tmp')
    temp.parent.mkdir(exist_ok=True)
    temp.write_text(html, encoding='utf-8')
    if PAGE.exists():
        temp.chmod(PAGE.stat().st_mode & 0o777)
    temp.replace(PAGE)
