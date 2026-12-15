"""Display audited scopes and open obligations with separate proof states."""
import csv
from pathlib import Path

ICONS = {'closed': '🟢', 'conditional': '🟡', 'open': '🩶'}


class Premises:
    def __init__(self, checked):
        with Path('Verification/premises.tsv').open() as f:
            rows = list(csv.DictReader(f, delimiter='\t'))
        self.rows = rows
        self.state = {}
        self.conditional = set()
        for r in rows:
            key, status = r['key'], r['state']
            if not key.isalnum() or key in self.state or status not in ICONS:
                raise ValueError(f'Bad premise row {r}')
            if (status == 'closed' and r['requires']) or (status == 'conditional' and not r['requires']):
                raise ValueError(f'Review the dependencies of {key}')
            if any(bool(r[k]) != (status != 'open') for k in ('module','declaration')):
                raise ValueError(f'Review the evidence for {key}')
            self.state[key] = status if checked(r['module']) else 'open'
            if status == 'conditional':
                self.conditional.add(r['module'])
        graph = {r['key']: r['requires'].split(',') if r['requires'] else [] for r in rows}
        visited = set()
        def visit(k, path):
            if k in visited:
                return
            if k in path or k not in self.state:
                raise ValueError(f'Invalid dependency {k} from {path}')
            for x in graph[k]:
                visit(x, path + (k,))
            visited.add(k)
        for k in graph:
            visit(k, ())
        with Path('Verification/services.tsv').open() as f:
            missing = {r['interface'] for r in csv.DictReader(f, delimiter='\t')} - self.state.keys()
            if missing:
                raise ValueError(f'Untracked services {missing}')
