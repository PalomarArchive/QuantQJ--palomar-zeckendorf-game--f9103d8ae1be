#!/usr/bin/env python3
"""Mechanical port of Lean source files to Lean's module system.
Usage: port.py <source checkout> <this repository> <list file>
The list file has one source path per line, relative to the source checkout (for example
`lean-additions/CandidateUnconditional.lean`). Each file is written to the root of this repository
under its own file name. For each file: a leading ordinary comment, if any, stays first; then a line
`module` and a blank line are inserted; each `import X` becomes `public import X`; a blank line and
`@[expose] public section` are inserted after the last import. Nothing else is touched."""
import os, sys
src, dst, lst = sys.argv[1], sys.argv[2], sys.argv[3]
paths = [l.strip() for l in open(lst) if l.strip()]
names = {os.path.basename(p)[:-5] for p in paths}
assert len(names) == len(paths)
total = 0
for p in paths:
    lines = open(os.path.join(src, p)).read().split('\n')
    pre = []
    if lines[0].startswith('/-') and not lines[0].startswith('/-!'):
        e = next(i for i, l in enumerate(lines) if l.rstrip().endswith('-/'))
        pre, lines = lines[:e + 1], lines[e + 1:]
    k = 0; last = -1
    while k < len(lines) and (lines[k].startswith('import ') or lines[k].strip() == ''):
        if lines[k].startswith('import '): last = k
        k += 1
    assert last >= 0 and not any(l.startswith('import ') for l in lines[last + 1:]), p
    head = []
    for l in lines[:last + 1]:
        if l.startswith('import '):
            m = l[len('import '):].strip()
            assert m == 'Mathlib' or m.startswith('Mathlib.') or m in names, (p, m)
            l = 'public ' + l
        head.append(l)
    out = pre + ['module', ''] + head + ['', '@[expose] public section'] + lines[last + 1:]
    open(os.path.join(dst, os.path.basename(p)), 'w').write('\n'.join(out))
    n = len(out) - 1 if out[-1] == '' else len(out)
    total += n
    print('ported', p, '->', os.path.basename(p), n, 'lines')
print('files:', len(paths), '| lines after the port:', total)
