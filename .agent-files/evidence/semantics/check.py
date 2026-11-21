"""Run in this directory after rocq c Sem.v && rocq c Dump.v."""
from pathlib import Path
import re
import subprocess

base = Path('base.p').read_text()
rows = base.splitlines()
inv, = [r for r in rows if r.startswith("fof('$_inversion_Sem.marked',")]
v, = re.findall(r'!\[(\w+)\]', inv)
atom = f'cSem_2emarked___24a1({v})'
branch = f'({v} = cSem_2eOne_2ek)'
outer = f'(cSem_2eOne_2et___24t({v}) => ({atom} => {branch}))'
assert outer in inv
h = inv.replace("Sem.marked'", "Sem.marked$heuristic'").replace(outer, f'({atom} => {branch})')

def run(name, text, args, status):
    path = Path(name + '.p')
    if path.name != 'base.p':
        path.write_text(text)
    log = subprocess.run(args + [str(path)], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout
    Path(name + '.log').write_text(log)
    assert 'SZS status ' + status in log, (name, log[-1000:])
    print(name, status)
    return log

fmb = ['vampire', '--saturation_algorithm', 'fmb', '-t', '10']
e = ['eprover', '--auto', '--cpu-limit=10', '--proof-object']
model = run('base', base, fmb, 'CounterSatisfiable')
run('omit', base + h + '\n', e, 'Theorem')
run('omit-axioms', '\n'.join(r for r in rows if ', conjecture,' not in r) + '\n' + h + '\n', e, 'Unsatisfiable')
run('omit-no-total', '\n'.join(r for r in rows if not r.startswith("fof('Sem.total',")) + '\n' + h + '\n', fmb, 'CounterSatisfiable')

# Isolate the other half of the interaction (not a ClosureGuards run).
lam, = [r for r in rows if r.startswith("fof('$_lam_") and 'p(c_24True)' in r]
x, = re.findall(r'!\[(\w+)\]', lam)
assert ']:(' in lam and lam.endswith(')).')
guarded_lam = lam.replace(']:(', f']:(cSem_2eOne_2et___24t({x}) => (')[:-1] + ').'
run('omit-guard-lambda', base.replace(lam, guarded_lam) + h + '\n', fmb, 'CounterSatisfiable')

# Independent check: from the complete two-element interpretation tables,
# CVC must prove every input axiom AND the negations of the conjecture and H.
records = re.findall(r'^tff\((.*?\))\.', model, re.M | re.S)
tables = '\n'.join('fof(' + r.replace('X:$i', 'X') + '.' for r in records if ',axiom,' in r)

def body(row):
    role, formula = row.split(', ', 2)[1:]
    assert row.endswith(').')
    return ('~' if role == 'conjecture' else '') + '(' + formula[:-2] + ')'

query = ' & '.join(map(body, rows)) + ' & ~' + body(h)
cvc = ['cvc4', '--lang=tptp', '--finite-model-find', '--tlimit=10000']
run('tables', tables + '\n', cvc, 'Satisfiable')
run('verify', tables + '\nfof(check, conjecture, (' + query + ')).\n', cvc, 'Theorem')
