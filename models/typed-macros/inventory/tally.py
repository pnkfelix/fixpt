import json, collections
defs=json.load(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'defs.json')))
def atoms(x):
    if isinstance(x,list):
        for y in x: yield from atoms(y)
    else: yield x
def heads(x):
    if isinstance(x,list):
        if x and isinstance(x[0],str): yield x[0]
        for y in x: yield from heads(y)
written=[d for d in defs if d['sig'] is not None and d['sigkind'] in ('macro','macro/addressed','poly')]
print(len(written),'written signatures')
c=collections.Counter()
for d in written:
    for a in set(atoms(d['sig'])): c[a]+=1
vocab=[a for a,_ in c.most_common()]
skip_label=lambda a: a
for a,n in c.most_common(90): print(f'{n:4} {a}')
