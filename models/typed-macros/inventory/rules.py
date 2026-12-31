import json, collections
defs=json.load(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'defs.json')))
def atoms(x):
    if isinstance(x,list):
        for y in x: yield from atoms(y)
    else: yield x
sr=[d for d in defs if d['kind']=='syntax-rules']
def feats(d):
    tr=d['tr']; body=tr[1:]
    f=set()
    if body and body[0]=='#:trailmarks': f.add('trailmarks'); body=body[2:]
    clauses=[c for c in body if isinstance(c,list) and len(c)==2]
    f.add('clauses=1' if len(clauses)==1 else 'clauses>1')
    pats=[c[0] for c in clauses]; tmpls=[c[1] for c in clauses]
    if any('...' in list(atoms(p)) for p in pats): f.add('ellipsis')
    if any('.' in list(atoms(p)) for p in pats): f.add('dotted tail')
    if any(d['name'] in list(atoms(t)) for t in tmpls): f.add('recursive')
    if any(a in ('define','define*','define-rec','begin') for t in tmpls for a in ([t[0]] if isinstance(t,list) and t else [])): f.add('defines')
    if any('define-syntax' in list(atoms(t)) for t in tmpls): f.add('defines a macro')
    if d.get('rec'): f.add('define-syntax-rec')
    return f
for group,ds in (('inferred',[d for d in sr if d['sig'] is None or d['sigkind']=='inferred']),
                 ('written',[d for d in sr if d['sig'] is not None and d['sigkind']!='inferred'])):
    c=collections.Counter()
    for d in ds:
        for x in feats(d): c[x]+=1
    print(group, len(ds), dict(c.most_common()))
    e=collections.Counter(d['exp'] for d in ds); print('  expected:', dict(e))
pr=[d for d in defs if d['kind'] in ('er-macro-transformer','sc-macro-transformer','rsc-macro-transformer')]
print('procedural', len(pr), 'with contract', sum(1 for d in pr if d['sig'] is not None))
