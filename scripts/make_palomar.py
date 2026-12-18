"""Build the Palomar package in D:/lean/g201/palomar from the working proof in D:/lean/g201/lean14.
Every file becomes a Lean module; the certificate text goes into the .lean files as string literals."""
import json, os, sys

SRC, OUT = 'D:/lean/g201/lean14', 'D:/lean/g201/palomar'
LOCAL = {'Checker', 'Data', 'Lanes', 'Tree', 'Load', 'Tables', 'Final', 'G3'} | {f'C{i:02}' for i in range(40)}


def rd(f):
    return open(os.path.join(SRC, f), encoding='utf8').read()


def wr(p, t):
    p = os.path.join(OUT, p)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    if not os.path.exists(p) or open(p, encoding='utf8', newline='').read() != t:  # unchanged files keep their build
        open(p, 'w', encoding='utf8', newline='\n').write(t)
    n = t.count('\n') + 1
    assert n <= 10000, (p, n)


def sub(t, a, b, k=1):
    assert t.count(a) == k, (a, t.count(a))
    return t.replace(a, b)


def port(text, extra=(), section=True):
    """`import X` -> `public import G201.X`, add the module header and expose everything"""
    lines = text.split('\n')
    imps = []
    while lines and lines[0].startswith('import '):
        m = lines.pop(0)[7:].strip()
        imps.append('public import ' + ('G201.' + m if m in LOCAL else m))
    head = ['module', ''] + imps + list(extra) + ['']
    return '\n'.join(head + (['@[expose] public section', ''] if section else []) + lines)


for f in ['Checker', 'Data', 'Lanes', 'Tree', 'Final', 'G3']:
    wr(f'G201/{f}.lean', port(rd(f + '.lean')))

load = rd('Load.lean')
load = sub(load, 'namespace G201.Load', 'end\n\npublic meta section\n\nnamespace G201.Load')
load = sub(load, '(← IO.FS.readFile f.getString)', 'f.getString', 2)
load = sub(load, '[gname e.i]))', '[gname e.i])) (forceExpose := true)')
wr('G201/Load.lean', port(load, ['public meta import Lean.Elab.Command', 'public meta import G201.Data']))

subs = open(os.path.join(SRC, 'subs.txt'), encoding='ascii').read()
assert '"' not in subs and '\\' not in subs
tables = sub(rd('Tables.lean'), 'load_subsets "subs.txt"', 'load_subsets "\n' + subs.rstrip('\n') + '\n"')
wr('G201/Tables.lean', port(tables, section=False))

for i in range(40):
    data = open(os.path.join(SRC, f'C{i:02}.txt'), encoding='ascii').read()
    assert '"' not in data and '\\' not in data
    prev = 'G201.Tables' if i == 0 else f'G201.C{i - 1:02}'
    wr(f'G201/C{i:02}.lean', f'module\n\npublic import {prev}\n\nload_clauses "\n{data.rstrip(chr(10))}\n"\n')

DOCS = {
    'def Set.IsAPOfLengthWith (s': '`s` is the arithmetic progression with first term `a`, difference `d` and `l` terms:\n'
        'it equals `{a + n • d | n < l}` and has exactly `l` elements.',
    'def Set.IsAPOfLength (s': '`s` is an arithmetic progression with `l` distinct terms, for some first term and difference.',
    'def Set.IsAPOfLengthFree (s': 'No subset of `s` is an arithmetic progression with `l` distinct terms.\n'
        'For `l ≤ 1` this holds for every `s`.',
    'noncomputable def Finset.maxAPFreeCard (k': 'The largest size of a subset of `s` that contains no arithmetic progression '
        'with `k` distinct terms.',
    'noncomputable def Erdos201.G (k': "Riddell's function: the largest `m` such that every set of `N` integers has a subset "
        'of size `m`\nwith no `k`-term arithmetic progression. It is written as the least value of `maxAPFreeCard k` over '
        'all\n`N`-element sets of integers. `G 3 N` is `G₃(N)` of Erdős Problem 201.',
}


def doc(t):
    """docstrings for the copied definitions; the definitions themselves are unchanged"""
    for k, v in DOCS.items():
        t = sub(t, k, f'/-- {v} -/\n{k}')
    return t


off = doc(rd('Official.lean'))
a, b = off.index('section copied'), off.index('end copied') + len('end copied')
copied = off[a:b]
challenge = f'''module

public import Mathlib

/-!
# Erdős Problem 201: small values of `G₃(N)`

`Erdos201.G k N` is the largest `m` such that every set of `N` integers has a subset of size `m` with no
`k`-term arithmetic progression. Riddell showed `G₃(14) ≤ 7` and expected equality (Erdős, *Problems and
results on combinatorial number theory*, 1973, p. 119); Erdős and Graham (1979, p. 333) later write that
Riddell shows `G₃(14) = 7`. The statement below says `G₃(N) = 7` for
`N = 14, 15, 16`.

The definitions are copied from google-deepmind/formal-conjectures (`ErdosProblems/201.lean` and
`FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`), Apache 2.0, The Formal Conjectures Authors.
Only the docstrings were added here.

Erdős states Riddell's function for sets of real numbers; this statement, like formal-conjectures, uses
integers. The two give the same values, because a finite set of reals can be replaced by integers with the
same order and the same three-term progressions. That equivalence is not proved in this repository.
-/

@[expose] public section

{copied}

theorem Erdos201.G_three_eq_seven : Erdos201.G 3 14 = 7 ∧ Erdos201.G 3 15 = 7 ∧ Erdos201.G 3 16 = 7 := by
  sorry
'''
wr('Challenge.lean', challenge)

sol = sub(off, '#print axioms G201.erdos_201_G_three\n', '')
sol = port(sol) + '''
/-- every 14 integers contain 7 with no 3-term progression, so `G₃(14) = 7`; the same value at 15 and 16 -/
theorem Erdos201.G_three_eq_seven : Erdos201.G 3 14 = 7 ∧ Erdos201.G 3 15 = 7 ∧ Erdos201.G 3 16 = 7 :=
  G201.erdos_201_G_three
'''
wr('Solution.lean', sol)

wr('lean-toolchain', open('D:/lean/mathlib4/lean-toolchain').read())
wr('lakefile.toml', '''name = "erdos201"
defaultTargets = ["Challenge", "Solution"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "v4.36.0"

[[lean_lib]]
name = "G201"

[[lean_lib]]
name = "Challenge"

[[lean_lib]]
name = "Solution"
''')
mm = json.load(open('D:/lean/mathlib4/lake-manifest.json'))
pk = [{'url': 'https://github.com/leanprover-community/mathlib4', 'type': 'git', 'subDir': None, 'scope': '',
       'rev': 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842', 'name': 'mathlib', 'manifestFile': 'lake-manifest.json',
       'inputRev': 'v4.36.0', 'inherited': False, 'configFile': 'lakefile.lean'}]
pk += [dict(p, inherited=True) for p in mm['packages']]
wr('lake-manifest.json', json.dumps({'version': mm['version'], 'packagesDir': '.lake/packages', 'packages': pk,
                                     'name': 'erdos201', 'lakeDir': '.lake'}, indent=1) + '\n')
wr('comparator.json', json.dumps({'challenge_module': 'Challenge', 'solution_module': 'Solution',
                                  'theorem_names': ['Erdos201.G_three_eq_seven'],
                                  'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice']}, indent=2) + '\n')
print('ok')
