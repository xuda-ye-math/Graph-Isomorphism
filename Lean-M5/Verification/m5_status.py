"""Display the isolated M5 acceptance graph, using only checked evidence."""

from graphlib import TopologicalSorter
import hashlib
import json
from pathlib import Path
import re
from explorer import current_map, source_map, render, publish

AUDIT = 'Verification.M5Audit'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source(module):
    require(re.fullmatch(r'\w+(?:\.\w+)*', module), f'Invalid module name {module}')
    file = Path(module.replace('.', '/') + '.lean')
    if module == 'GraphIso' or module.startswith('GraphIso.'):
        return Path('External/graph-iso-lean') / file
    if module.startswith('Workspace.Turing.'):
        return Path('External/GraphIsomorphismLog2') / file
    return file


def acceptance(logs):
    verified = set()
    for line in (logs / 'M5-Checksums.sha256').read_text().splitlines():
        h, n = line.split('  ')
        require(n.startswith('M5-') and n == Path(n).name and n not in verified and
                h == digest(logs / n), f'Invalid or changed evidence {n}')
        verified.add(n)

    def read(name):
        path = logs / ('M5-' + name)
        require(path.name in verified, f'No digest for {name}')
        return json.loads(path.read_text())

    summary, build, replay = map(read, ['Summary.json', 'success.json', 'replayed.json'])
    require(summary['root'] == AUDIT and summary['premise'] == 'GI.CFSG' and
            set(build['roots']) == {AUDIT} and replay['tools'] == build['tools'] and
            replay['build'] == digest(logs / 'M5-success.json') and
            replay['totals'] == summary['project'] and
            replay['totals']['modules'] + summary['source']['modules'] ==
            summary['buildModules'] == build['modules'], 'Mismatched verification roots')
    for name in ('graph.json', 'sources.tsv'):
        f = logs / ('M5-' + name)
        require(f.name in verified and digest(f) == build['evidence'][name], f'Changed {name}')
    for part in ('solver', 'source'):
        record = read(part + '-kernel.json')
        require(record['totals'] == summary[part], f'Mismatched {part} inventory')
    require({'M5-Axioms.log', 'M5-Replay.log', 'M5-solver-kernel.log', 'M5-source-kernel.log',
             'M5-bind.json', 'M5-archives.json', 'M5-solver.json', 'M5-Interface.log',
             'M5-Interface.sha256', 'M5-Paths.log', 'M5-Paths.sha256', 'M5-Compilation.tsv', 'M5-Build.log', 'M5-modules.txt',
             'M5-layers.txt', 'M5-products.sha256'} <= verified, 'Incomplete evidence')
    for name, expected in [('M5-modules.txt', build['evidence']['modules.txt']),
                           ('M5-layers.txt', replay['plan']), ('M5-products.sha256', replay['products'])]:
        require(digest(logs / name) == expected, f'Changed {name}')
    bound = read('bind.json')
    require(bound['build'] == replay['build'] and bound['replay'] == digest(logs / 'M5-replayed.json'),
            'Foundation does not correspond to this build and replay')
    tools = dict(build['tools'])
    tools['Verification/m5_dependencies.py'] = record['context']['checker']
    tools['Verification/m5_foundation.py'] = bound['checker']
    for suffix in ('Interface', 'Paths'):
        h, path = (logs / f'M5-{suffix}.sha256').read_text().strip().split('  ')
        require(path == f'Verification/M5{suffix}.lean', f'Unexpected {suffix} checker')
        tools[path] = h
    same = all(Path(name).is_file() and digest(Path(name)) == h for name, h in tools.items())
    if not same:
        print('A tool or interface client differs from the recorded run. Marking the graph stale.')
    return summary, same


def proof_page(graph, manifest, updated, eligible):
    lines = manifest.splitlines()
    require(lines[0].split() == ['module', 'original-sha256', 'checked-sha256'], 'Bad source list')
    expected = {n: h for n, h, _ in (s.split('\t') for s in lines[1:])}
    require(set(graph) == set(expected) and len(lines) == 1 + len(graph), 'Incomplete import manifest')
    files = {k: source(k) for k in graph}
    current = {}
    for name in TopologicalSorter(graph).static_order():
        path = files[name]
        current[name] = (eligible and path.is_file() and digest(path) == expected[name] and
                         all(current[d] for d in graph[name]))
    nodes = current_map(current.__getitem__, files)
    require(nodes['Main']['module'] == AUDIT, 'Missing verification root')
    sources = source_map(nodes, files, graph, current.__getitem__)
    require(sources.keys() == graph.keys(), 'Missing source cards')
    # The finite proof map is the transitive reduction on the selected modules.
    # An import path is not evidence that every definition in that file is used.
    cards = {n['module']: n for n in nodes.values()}
    require(len(cards) == len(nodes), 'Repeated proof module')
    ancestors = {}
    for name in current:
        deps = graph[name]
        ancestors[name] = (set(deps) & cards.keys()) | {v for u in deps for v in ancestors[u]}
        if name in cards:
            direct = ancestors[name] - {v for u in ancestors[name] for v in ancestors[u]}
            require({cards[u]['id'] for u in direct} == set(cards[name]['deps']),
                    f'Proof map needs a fresh review at {name}')
    print(f"{len(nodes)} proof cards, {sum(current.values())}/{len(files)} matching sources. "
          f"Joint audit: {nodes['Main']['s']}.")
    return render(nodes, sources, updated)


def refresh():
    logs = Path('Logs')
    summary, eligible = acceptance(logs)
    graph = json.loads((logs / 'M5-graph.json').read_text())
    require(len(graph) == summary['buildModules'], 'Incorrect module count')
    page = proof_page(graph, (logs / 'M5-sources.tsv').read_text(), summary['completedUTC'], eligible)
    publish(page)
