"""Lexical early warnings for the project. Kernel dependency auditing is separate."""
from pathlib import Path
import re

forbidden = re.compile(r'\b(sorry|admit|axiom|native_decide|implemented_by|unsafe)\b')
tokens = re.compile(r'/-|-/|--[^\n]*|"(?:[^"\\]|\\.)*"')
marker = re.compile(r'/-|-/')

def code_only(text):
    """Mask comments while retaining line numbers and nested comment boundaries."""
    end = pos = depth = 0
    parts = []
    while m := (marker if depth else tokens).search(text, pos):
        pos = m.end()
        if not depth and m[0].startswith('"'):
            continue
        if not depth and m[0] == '-/':
            continue
        if not depth:
            parts.append(text[end:m.start()])
            end = m.start()
        if m[0] == '/-':
            depth += 1
        elif m[0] == '-/':
            depth -= 1
        if not depth:
            parts.append(' ' + '\n' * text[end:pos].count('\n'))
            end = pos
    if depth:
        return text
    return ''.join(parts) + text[end:]

if __name__ == '__main__':
    import sys
    errors = 0
    for root in sys.argv[1:]:
        for src in Path(root).rglob('*.lean'):
            for i, line in enumerate(code_only(src.read_text()).splitlines(), 1):
                if forbidden.search(line):
                    print(f'{src}:{i}: {line.strip()}')
                    errors += 1
    if errors:
        sys.exit('Review source markers before certification.')

