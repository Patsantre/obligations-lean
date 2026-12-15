from collections import defaultdict
import sys,runpy,csv
if len(sys.argv) not in (2,3):
 raise SystemExit("python3 Audit/verify-scope.py path/to/edges.tsv [theorem]")

api=runpy.run_path('Audit/verify-links.py')
nodes=api['read'](sys.argv[1])
edges=defaultdict(list)
for key,(kind,t,v) in nodes.items():
 for child in v:
  if child!='Obligations.Audit.Paragraphs.certificate':edges[child].append(key)
def up(root):
 seen=set()
 todo=[root]
 while todo:
  k=todo.pop()
  if k not in seen:
   seen.add(k)
   todo.extend(edges[k])
 return seen
roots={k for k in up('Obligations.Audit.BookGround.full105') if nodes[k][0]=='thm' and k.endswith('105')}
focus=sys.argv[2] if len(sys.argv)==3 else 'Obligations.Audit.BookChoiceGroups.accepted105'
assert focus in roots
direct=api['reach'](nodes,focus,True)
rows=list(csv.DictReader(open('Audit/PointLinks.tsv'),delimiter='\t'))
assert len(rows)==272
with sys.stdout as f:
 print('point','selected',focus.split('.')[-1],'roots','example',sep='\t',file=f)
 a=b=0
 for r in rows:
  hits=up(r['selected']) & roots
  assert (focus in hits)==(r['selected'] in direct)
  a+=focus in hits
  b+=bool(hits)
  print(r['point'],r['selected'],int(focus in hits),len(hits),min(hits,default='-'),sep='\t',file=f)
print(len(roots),a,b,file=sys.stderr)

