"""Inventory first-party device definitions (including helpers) without importing the target.
Usage: python3 examples/scan_sources.py CLEAN_PRIMUS_TURBO_CHECKOUT > sources.tsv
"""
import ast
from pathlib import Path
import re
import subprocess
import sys

root = Path(sys.argv[1])
subprocess.run(['git', '-C', root, 'diff', '--quiet', 'HEAD', '--'], check=True)
paths = subprocess.check_output(['git', '-C', root, 'ls-files', '-z']).decode().split('\0')
print('path\tline\tkind\tdefinition')
for path in map(Path, filter(None, paths)):
    if 'jax' in path.parts or path.suffix not in {'.py', '.c', '.cpp', '.cc', '.cu', '.hip', '.h', '.hpp', '.cuh'}:
        continue
    text = (root / path).read_text()
    sites = []
    if path.suffix == '.py':
        for node in ast.walk(ast.parse(text)):
            if isinstance(node, ast.FunctionDef):
                for dec in node.decorator_list:
                    name = ast.unparse(dec.func if isinstance(dec, ast.Call) else dec)
                    if name in {'flyc.kernel', 'triton.jit', 'gluon.jit', 'flyc.jit'}:
                        sites.append((node.lineno, name, node.name))
            elif isinstance(node, ast.Constant) and isinstance(node.value, str):
                if re.search(r'__global__|@(?:triton|gluon|flyc)\.(?:kernel|jit)\b', node.value):
                    sites.append((node.lineno, 'source-or-doc-literal', '<literal>'))
    else:
        text = re.sub(r'/\*.*?\*/|//[^\n]*', lambda m: '\n' * m[0].count('\n'), text, flags=re.S)
        for hit in re.finditer(r'\b__global__\b', text):
            decl = re.match(r'(?:\s*__launch_bounds__\s*\([^;{}]*?\)\s*(?=\w)|\s*void\b)*\s*(?!__launch_bounds__\b)(\w+)\s*\(', text[hit.end():])
            if not decl:
                raise ValueError(f'unclassified device declaration: {path}:{text[hit.start():hit.end()+100]}')
            sites.append((1 + text.count('\n', 0, hit.start()), 'native', decl[1]))
    for line, kind, name in sorted(sites) or [(0, 'file-only', '-')]:
        print(path, line, kind, name, sep='\t')
