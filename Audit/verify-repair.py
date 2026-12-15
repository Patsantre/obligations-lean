"""Trace the shared repair example in Lean statements, definitions and proof terms."""
from pathlib import Path
import sys
import runpy

files = {}
for path in sorted(Path('Audit').glob('Book*.lean')):
    hits = [str(i) for i,line in enumerate(path.read_text().splitlines(),1)
            if 'workSource repair' in line]
    if hits:
        files[path.stem] = ','.join(hits)

if sys.argv[1:2] == ['--lean']:
    subset = sorted(sys.argv[2:] or files)
    assert set(subset) <= files.keys()
    for name in subset:
        print('import Audit.' + name)
    print('import Lean\nopen Lean')
    print('def repairModules : List Name := ['+', '.join('`Audit.'+n for n in subset)+']')
    print(r"""set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let basic := `Obligations.Audit.BookFill.ChargeTests.repair
  let alt := `Obligations.Audit.BookFill.ChargeTests.hypotheticalRepair
  let award := `Obligations.Audit.BookCashElectionTests.award
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless repairModules.contains mod do continue
    let mut count := 0
    for c in env.header.moduleData[i]!.constants do
      if c.isUnsafe then continue
      let t := c.type.getUsedConstants
      let v := (c.value?.map Expr.getUsedConstants).getD #[]
      let kind := if t.contains basic then "statement"
                  else if v.contains basic then (match c with | .thmInfo _ => "proof" | _ => "definition")
                  else "-"
      let hypothesis := t.contains alt || v.contains alt || t.contains award || v.contains award
      if kind != "-" || hypothesis then
        IO.println s!"{mod}\t{c.name}\t{kind}\t{hypothesis}"
        count := count + 1
    if count == 0 then IO.println s!"{mod}\t-\t-\tfalse"
""")
    sys.exit()

assert len(sys.argv)==3, "usage: verify-repair.py edges.tsv references.tsv"
graph = runpy.run_path("Audit/verify-links.py")
nodes = graph["read"](sys.argv[1])
root = 'Obligations.Audit.'
job = root+'BookCoercion.job'
repair = root+'BookFill.ChargeTests.repair'
alt = root+'BookFill.ChargeTests.hypotheticalRepair'
award = root+'BookCashElectionTests.award'
assert job in nodes and repair in nodes and alt in nodes
assert award in nodes[alt][2] and award not in nodes[repair][2]
assert {repair,alt} <= set(nodes[job][2])
without = dict(nodes)
without[job] = ('def', [], [])
for name in ('author105','contrast105','exact105','independent105','once105','each105'):
    start = root+'BookAuthorSources.'+name
    assert job in graph['reach'](nodes,start),name
    assert repair not in graph['reach'](without,start),name
for name in ('BookSourceOrders.each105','BookSharedSources.executable105'):
    deps = graph['reach'](nodes,root+name)
    assert repair in deps and not {job,alt,award}.intersection(deps),name

ns=root+'BookRepairDefault.'
deps=graph['reach'](nodes,ns+'repair105',True)
for lemma in ('exactChange','simultaneous','repairTransfer','extendLeft','extendRight',
              'throughTill','move','finalStable','transfer105'):
    assert ns+lemma in deps,lemma
assert root+'BookFill.block_all' in deps
paired=graph['reach'](nodes,ns+'paired105',True)
for lemma in ('BookRepairDefault.throughTill','BookFill.ChargeTests.checked_balances',
              'BookCoercion.amounts_exact','BookCoercion.plan_exact'):
    assert root+lemma in paired,lemma

uses={}
for line in Path(sys.argv[2]).read_text().splitlines():
    mod,decl,where,hyp=line.split('\t')
    name=mod.removeprefix('Audit.')
    assert name in files
    if hyp=='true':
        allowed={
            'BookFillWorkTests': {'hypotheticalRepair','hypotheticalRepairOK'},
            'BookRepairDefault': {'exactChange','hypotheticalBasis','unchanged','simultaneous'},
            'BookRepairTransport': {'repairTransfer'},
            'BookRepairPaired': {'paired105'},
        }
        assert decl.split('.match_')[0].split('.')[-1] in allowed.get(name,set()),decl
    uses.setdefault(name,set()).add(where)
assert uses.keys()==files.keys()
print('module\tlines\tdirect dependency')
for name,lines in files.items():
    kinds=uses[name]-{'-'}
    print(name,lines,','.join(sorted(kinds)) or 'no direct reference',sep='\t')
