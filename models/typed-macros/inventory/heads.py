import json, collections
defs=json.load(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'defs.json')))
names={d['name'] for d in defs}
def heads(x, quoted=False):
    if isinstance(x,list) and x:
        h=x[0]
        if isinstance(h,str):
            if h in ('quote',"'"): return
            yield h
        for y in x[1:]: yield from heads(y)
c=collections.Counter()
for d in defs:
    if d['kind']!='syntax-rules': continue
    body=d['tr'][1:]
    if body and body[0]=='#:trailmarks': body=body[2:]
    for cl in body:
        if isinstance(cl,list) and len(cl)==2:
            pv=set(a for a in __import__('itertools').chain([]) )
            for h in set(heads(cl[1])): c[h]+=1
macro_heads={h:n for h,n in c.items() if h in names}
print('heads in templates (clauses using each), not macros defined in the corpus:')
print(', '.join(f'{h} {n}' for h,n in c.most_common() if h not in names and not h.startswith('%'))[:2500])
print('\nuses of corpus macros in templates:', sum(macro_heads.values()))
