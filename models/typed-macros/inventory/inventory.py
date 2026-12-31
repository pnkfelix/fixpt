import re, sys, glob, json, collections
import os; ROOT=os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../crates/')
FILES=sorted(set(glob.glob(ROOT+'fixpt-fx26/tests/programs/**/*.fx', recursive=True)
             + glob.glob(ROOT+'fixpt-cli/tests/programs/**/*.fx', recursive=True)))
def tokens(s):
    i=0; n=len(s)
    while i<n:
        c=s[i]
        if c in ' \t\r\n': i+=1; continue
        if c==';':
            while i<n and s[i]!='\n': i+=1
            continue
        if s.startswith('#|',i):
            j=s.find('|#',i); i=j+2; continue
        if s.startswith('#;',i): yield ('#;',); i+=2; continue
        if c in '([': yield ('(',); i+=1; continue
        if c in ')]': yield (')',); i+=1; continue
        if c in "'`": yield ('atom', c); i+=1; continue
        if c==',':
            if s.startswith(',@',i): yield ('atom',',@'); i+=2
            else: yield ('atom',','); i+=1
            continue
        if c=='"' or s.startswith('#u8"',i) or s.startswith('#r',i) and (i+2<n and s[i+2] in '"#'):
            if s.startswith('#r',i):
                j=i+2; h=0
                while s[j]=='#': h+=1; j+=1
                end='"'+'#'*h; k=s.find(end,j+1); yield ('atom','<str>'); i=k+len(end); continue
            j=s.index('"',i)+1
            while s[j]!='"':
                j+= 2 if s[j]=='\\' else 1
            yield ('atom','<str>'); i=j+1; continue
        if s.startswith('#\\',i):
            j=i+3
            while j<n and s[j] not in ' \t\r\n()[]': j+=1
            yield ('atom','<char>'); i=j; continue
        if c=='|':
            j=s.index('|',i+1); yield ('atom','<sym>'); i=j+1; continue
        j=i
        while j<n and s[j] not in ' \t\r\n()[];"': j+=1
        yield ('atom', s[i:j]); i=j
def parse(s):
    out=[]; stack=[out]; skip=0; toks=list(tokens(s)); pend_skip=[]
    for t in toks:
        if t[0]=='#;': pend_skip.append(len(stack)); continue
        if t[0]=='(':
            stack.append([]); continue
        if t[0]==')':
            l=stack.pop(); stack[-1].append(l)
        else: stack[-1].append(t[1])
    return out
def atoms(x):
    if isinstance(x,list):
        for y in x: yield from atoms(y)
    else: yield x
def heads(x):
    if isinstance(x,list):
        if x and isinstance(x[0],str): yield x[0]
        for y in x: yield from heads(y)
defs=[]
def walk(form, f, exp, top):
    if not isinstance(form,list): return
    if form and form[0]=='define-syntax' and len(form)>=3:
        rest=form[2:]
        sig=None; tr=rest[-1]
        if len(rest)==2: sig=rest[0]
        kind=tr[0] if isinstance(tr,list) and tr else tr
        sk = (sig[0] if isinstance(sig,list) and sig else ('inferred' if kind=='syntax-rules' else 'none')) if sig is not None else ('inferred' if kind=='syntax-rules' else 'none')
        defs.append(dict(file=f, name=form[1] if isinstance(form[1],str) else '?', top=top, exp=exp,
                         sigkind=sk, kind=kind, sig=sig, tr=tr))
    if form and form[0]=='define-syntax-rec':
        for d in form[1:]:
            if isinstance(d,list) and d:
                rest=d[1:]; tr=rest[-1]; sig=rest[0] if len(rest)==2 else None
                kind=tr[0] if isinstance(tr,list) and tr else tr
                defs.append(dict(file=f, name=d[0], top=top, exp=exp, sigkind=(sig[0] if isinstance(sig,list) else 'inferred'), kind=kind, sig=sig, tr=tr, rec=True))
    for y in form: walk(y,f,exp,False)
bad=[]
for f in FILES:
    s=open(f,encoding='utf8').read()
    if 'define-syntax' not in s: continue
    m=re.search(r'^;; ([=!])', s, re.M)
    exp={'=':'value','!':'refused'}.get(m.group(1) if m else '', 'other')
    try: forms=parse(s)
    except Exception as e: bad.append((f,str(e))); continue
    for fm in forms: walk(fm, f.replace(ROOT,''), exp, True)
json.dump(defs, open(__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), 'defs.json'),'w'))
print(len(FILES),'files;', len(defs),'macro definitions; unparsed', len(bad))
for b in bad[:5]: print('  ',b)
c=collections.Counter((str(d['sigkind']),str(d['kind'])) for d in defs)
for k,v in c.most_common(): print(v,k)
