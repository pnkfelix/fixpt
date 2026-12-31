import json, collections
defs=json.load(open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'defs.json')))
def atoms(x):
    if isinstance(x,list):
        for y in x: yield from atoms(y)
    else: yield x
# For each ellipsis in a template: the subtemplate repeated, and whether it
# is a lone pattern variable that was itself repeated the same way in the
# pattern (passed whole), or a new arrangement (reshaped).
def ell_subs(t):
    if isinstance(t,list):
        for i,y in enumerate(t):
            if y=='...' and i>0: yield t[i-1]
            yield from ell_subs(y)
def pat_ell_units(p):
    return [x for x in ell_subs(p)]
whole=0; reshaped=0; macros_reshape=set(); macros_ell=set()
for d in defs:
    if d['kind']!='syntax-rules': continue
    body=d['tr'][1:]
    if body and body[0]=='#:trailmarks': body=body[2:]
    for cl in body:
        if not (isinstance(cl,list) and len(cl)==2): continue
        p,t=cl
        punits=[json.dumps(u) for u in pat_ell_units(p)]
        for u in ell_subs(t):
            macros_ell.add((d['file'],d['name']))
            if json.dumps(u) in punits: whole+=1
            else:
                reshaped+=1; macros_reshape.add((d['file'],d['name']))
print('ellipses in templates: repeating a pattern unit as it was', whole, '; reshaped', reshaped)
print('macros with template ellipses', len(macros_ell), '; with a reshaping one', len(macros_reshape))
for m in sorted(macros_reshape)[:8]: print('  ', m)
