#!/usr/bin/env python3
"""Checks the port.
Usage: port_check.py <source checkout at the commit named in PORTING.md> <this repository> <list file>
1. undoes the mechanical edits of PORTING.md in each ported file and compares it with its source,
   byte for byte;
2. checks that every .lean file of this repository starts (after ordinary comments) with `module`
   and has at most 10,000 lines, and that Challenge.lean has at most 1,000 lines and 100 KiB;
3. searches the .lean files, comments removed, for sorry / axiom / native_decide / admit."""
import os, re, sys
src, dst, lst = sys.argv[1], sys.argv[2], sys.argv[3]
paths = [l.strip() for l in open(lst) if l.strip()]
bad = []; tot = 0
for sp in paths:
    text = open(os.path.join(src, sp)).read()
    p = open(os.path.join(dst, os.path.basename(sp))).read()
    p = p.replace('module\n\n', '', 1).replace('\n\n@[expose] public section', '', 1)
    p = re.sub(r'^public import (\S+)', lambda m: 'import ' + m.group(1), p, flags=re.M)
    n = len(text.splitlines()); tot += n
    print('source', sp, n, 'lines ->', os.path.basename(sp), '| identical after undoing the port:', p == text)
    if p != text: bad.append(sp)
print('ported files:', len(paths), '| source lines:', tot)
print('ported files that differ from source after undoing the port:', bad)
allf = []
for root, dirs, files in os.walk(dst):
    dirs[:] = [d for d in dirs if d not in ('.lake', '.git')]
    allf += [os.path.join(root, f) for f in files if f.endswith('.lean')]
nomod = []; big = []; hits = []; mx = 0
for p in sorted(allf):
    t = open(p).read(); n = len(t.splitlines()); mx = max(mx, n)
    if n > 10000: big.append(os.path.relpath(p, dst))
    code = re.sub(r'/-.*?-/', '', t, flags=re.S); code = re.sub(r'--.*', '', code)
    if not code.lstrip().startswith('module'): nomod.append(os.path.relpath(p, dst))
    for kw in ('sorry', 'axiom', 'native_decide', 'admit'):
        if re.search(r'\b' + kw + r'\b', re.sub(r'#print axioms', '', code)): hits.append((os.path.relpath(p, dst), kw))
print('.lean files:', len(allf), '| without module header:', nomod, '| over 10,000 lines:', big, '| longest:', mx, 'lines')
c = open(os.path.join(dst, 'Challenge.lean')).read()
print('Challenge.lean:', len(c.splitlines()), 'lines,', len(c.encode()), 'bytes')
print('keyword hits outside comments (`#print axioms` commands not counted):', hits)
