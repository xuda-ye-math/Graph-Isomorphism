"""Display audited scopes and open obligations with separate proof states."""
import csv
from pathlib import Path

ICONS = {'closed': '🟢', 'conditional': '🟡', 'open': '🩶'}


class Premises:
    def __init__(self, checked):
        with Path('Verification/premises.tsv').open() as f:
            rows = list(csv.DictReader(f, delimiter='\t'))
        self.rows = rows
        self.review = {}
        self.state = {}
        evidence = set()
        self.conditional = set()
        for r in rows:
            key, status = r['key'], r['state']
            if not key.isalnum() or key in self.state or status not in ICONS:
                raise ValueError(f'Bad premise row {r}')
            if (status == 'closed' and r['requires']) or (status == 'conditional' and not r['requires']):
                raise ValueError(f'Review the dependencies of {key}')
            if any(bool(r[k]) != (status != 'open') for k in ('module','declaration')):
                raise ValueError(f'Review the evidence for {key}')
            if not r['target'] or not r['track'] or not r['scope']:
                raise ValueError(f'Missing description for {key}')
            if status != 'open':
                if r['declaration'] in evidence:
                    raise ValueError(f'Repeated declaration for {key}')
                evidence.add(r['declaration'])
            self.review[key] = r
            self.state[key] = status if r['module'] and checked(r['module']) else 'open'
            if status == 'conditional':
                self.conditional.add(r['module'])
        graph = {r['key']: r['requires'].split(',') if r['requires'] else [] for r in rows}
        visited = set()
        def visit(k, path):
            if k in visited:
                return
            if k in path or k not in self.state:
                raise ValueError(f'Invalid dependency {k} from {path}')
            if len(set(graph[k])) != len(graph[k]):
                raise ValueError(f'Repeated premise for {k}')
            for x in graph[k]:
                visit(x, path + (k,))
            visited.add(k)
        for k in graph:
            visit(k, ())
        with Path('Verification/services.tsv').open() as f:
            self.services = list(csv.DictReader(f, delimiter='\t'))
            for r in self.services:
                key, state = r['interface'], r['status']
                if key not in self.review:
                    raise ValueError(f'Untracked service {key}')
                if state == 'planned':
                    state = 'open'
                if state != 'parameter' and self.review[key]['state'] != state:
                    raise ValueError(f'Service and premise statuses disagree for {key}')


if __name__ == '__main__':
    # Check links and state labels. Inventory.lean checks the actual proofs.
    def local_module(name):
        path = Path(*name.split('.')).with_suffix('.lean')
        if not path.is_file():
            raise SystemExit(f'No source for {name} in the premise register')
        return True

    table = Premises(local_module)
    print(f'Checked {len(table.review)} registry entries and their dependencies.')
