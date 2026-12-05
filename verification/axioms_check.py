#!/usr/bin/env python3
"""Usage: axioms_check.py <build log>. Reads every `#print axioms` result of the log (a result may
be wrapped over several lines), prints each on one line, then the distinct axiom lists with their
counts."""
import re, sys, collections
t = open(sys.argv[1]).read()
c = collections.Counter()
for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", t):
    ax = [x.strip() for x in m.group(2).split(',')]
    print("'%s' depends on axioms: [%s]" % (m.group(1), ', '.join(ax)))
    c[', '.join(sorted(ax))] += 1
n = len(re.findall(r"depends on axioms", t)); k = len(re.findall(r"does not depend on any axioms", t))
print("results with an axiom list:", sum(c.values()), "of", n, "| results with no axioms:", k)
for a, b in c.items(): print(b, "x [" + a + "]")
