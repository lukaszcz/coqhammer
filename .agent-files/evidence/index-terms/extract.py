#!/usr/bin/env python3
"""Print, per family, the index equations of its inverse and the result type of
its constructor axiom, from a Hammer_transl log.  Usage: extract.py LOG"""
import re, sys

def short(s):
    s = re.sub(r'Corelib\.Init\.(Datatypes|Nat|Peano)\.', '', s)
    s = re.sub(r'Reader\.|IndexTerms\.', '', s)
    s = re.sub(r'var_\d+_\$Anonymous_\d+', lambda m: 'i' + m.group(0).split('_')[1], s)
    s = re.sub(r'var_(?:var_)*(?:\d+_)?([A-Za-z\']+)(?:_\d+)+', r'\1', s)
    s = re.sub(r'\b\d+_([A-Za-z\']+)\b', r'\1', s)
    s = re.sub(r'v_CANONICAL_(\d+)', r'v\1', s)
    s = re.sub(r'\$_fix_\d+_v\d+', '$_fix', s)
    return s

def towers(s):
    """Abbreviate a successor tower of height > 12 as S^k(O)."""
    def one(m):
        k = len(m.group(1)) // len('(S @ ')
        tail = 'O' + ')' * k
        return f'S^{k}(O)' if m.group(2).startswith(tail) else m.group(0)
    return re.sub(r'((?:\(S @ ){13,})(O\)+)', lambda m: (
        f'S^{len(m.group(1)) // 5}(O)' + m.group(2)[1 + len(m.group(1)) // 5:]
        if len(m.group(2)) - 1 >= len(m.group(1)) // 5 else m.group(0)), s)

def app(t):
    """Render '((f @ a) @ b)' as f(a,b)."""
    t = t.strip()
    def parse(i):
        if t[i] == '(':
            l, i = parse(i + 1)
            if t[i:i+3] == ' @ ':
                r, i = parse(i + 3)
                assert t[i] == ')', t[i:]
                return ('app', l, r), i + 1
            if t[i:i+3] == ' = ':
                r, i = parse(i + 3)
                return ('eq', l, r), i + 1
            assert t[i] == ')', t[i:]
            return l, i + 1
        j = i
        while j < len(t) and t[j] not in ' ()':
            j += 1
        return ('atom', t[i:j]), j
    def show(n):
        if n[0] == 'atom':
            return n[1]
        if n[0] == 'eq':
            return show(n[1]) + ' = ' + show(n[2])
        args = []
        while n[0] == 'app':
            args.append(n[2]); n = n[1]
        return show(n) + '(' + ','.join(show(a) for a in reversed(args)) + ')'
    try:
        n, _ = parse(0)
        return show(n)
    except Exception:
        return t

def balanced(s, start):
    depth = 0
    for i in range(start, len(s)):
        if s[i] == '(':
            depth += 1
        elif s[i] == ')':
            depth -= 1
            if depth == 0:
                return s[start:i + 1]
    return s[start:]

seen = set()
for line in open(sys.argv[1]):
    line = towers(short(line.rstrip('\n')))
    name = line.split(':', 1)[0]
    if name in seen:
        continue
    if name.startswith('$_inversion_'):
        seen.add(name)
        eqs = []
        for m in re.finditer(r'\(i\d+ = ', line):
            eqs.append(app(balanced(line, m.start())))
        print(f'{name[12:]:8} inverse      ' + ' ; '.join(eqs))
    elif name.startswith('$_type_') or (not name.startswith('$') and name in ('st',)):
        # constructor statement (predicate) or lifted constructor type: last HasType/atom
        seen.add(name)
        body = line.split(':', 1)[1]
        m = list(re.finditer(r'\(\$HasType @ \(+var_\d+', body))
        if name.startswith('$_type_'):
            k = body.rfind('@ (')
            # result membership: the last '@ (<family> @ ...' group
            idx = [x.start() for x in re.finditer(r'\) @ \((?:\(*)(app2|app3|fam_\w+|joined)', body)]
            if idx:
                res = app(balanced(body, idx[-1] + 4))
                print(f'{"":8} constructor  ' + res)
        else:
            idx = body.rfind('((stepv')
            print(f'{"":8} constructor  ' + app(balanced(body, idx)))
