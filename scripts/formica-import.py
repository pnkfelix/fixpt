#!/usr/bin/env python3
"""Translate AnTT's core fixtures into Formica's S-expressions (`TODO.md` §373).

    scripts/formica-import.py ANTT/fixtures tests/formica

Reads `accept/*/*.core.antt` and `reject/*/*.core.antt` (and the `.core.nf`
beside them) and writes `accept/AREA/NAME.formica`, `reject/...`, `NAME.nf`,
`STAGES.tsv` and `LEFT-OUT.tsv`. Written from the documentation of AnTT's core
text (`antt/crates/antt-text/src/lib.rs`'s heading, `antt/docs/listing.md`),
not from its parser. What the output means is `docs/formica-rules.md`.

It checks nothing but names. A fixture that it cannot say in Formica is left
out, with the reason; it never writes an approximation.
"""
import os
import re
import sys
import threading


class Cannot(Exception):
    """This fixture cannot be written in Formica; the reason."""


class Fault(Exception):
    """The importer could not read a fixture that it should."""


# ---------------------------------------------------------------- the lexer

SINGLE = set("(){}:;,.=→λ×⊔?|[]@↦∧∨⊤⊥⟨⟩")
KEYWORDS = set("""let in the Type record 𝕀 𝔽 Υ Ext PathP Path Sub in_s out_s coe
    fcoe tcoe hcom V vin vproj box cap data where elim sealed symbol axiom
    com""".split())


class Tok:
    __slots__ = ("kind", "text", "pos", "end", "mark")

    def __init__(self, kind, text, pos, end, mark=0):
        self.kind, self.text, self.pos, self.end = kind, text, pos, end
        self.mark = mark

    def __repr__(self):
        return f"{self.kind}:{self.text}"


def lex(src):
    toks, i, n = [], 0, len(src)
    after_dot = False                   # the last token was a projection's dot
    while i < n:
        c = src[i]
        if c in " \n":
            i += 1
            continue
        if src.startswith("--", i):     # a word may hold but not begin with it
            while i < n and src[i] != "\n":
                i += 1
            continue
        if src.startswith("{-", i):
            depth, i = 1, i + 2
            while depth:
                if src.startswith("{-", i):
                    depth, i = depth + 1, i + 2
                elif src.startswith("-}", i):
                    depth, i = depth - 1, i + 2
                else:
                    i += 1
            continue
        if c == "\\":
            raise Cannot("a native literal")
        if c == "." and toks and toks[-1].end == i and i + 1 < n \
                and src[i + 1] not in " \n" and not src.startswith("{-", i + 1):
            toks.append(Tok("proj", ".", i, i + 1))
            i, after_dot = i + 1, True
            continue
        if c in SINGLE:
            toks.append(Tok("sym", c, i, i + 1))
            i, after_dot = i + 1, False
            continue
        start = i
        if c == '"':
            text, i = "", i + 1
            while src[i] != '"':
                m = re.compile(r"\\u\{([0-9a-f]+)\}").match(src, i)
                if m:
                    text, i = text + chr(int(m[1], 16)), m.end()
                else:
                    text, i = text + src[i], i + 1
            i, kind = i + 1, "name"
        else:
            while i < n and src[i] not in ' \n"\\' and src[i] not in SINGLE:
                i += 1
            text = src[start:i]
            kind = "num" if re.fullmatch(r"[0-9]+", text) else \
                "kw" if text in KEYWORDS and not after_dot else "name"
            if after_dot:
                kind = "name"
        tok = Tok(kind, text, start, i)
        if kind == "name" and not after_dot:
            m = re.compile(r"@([1-9][0-9]*)").match(src, i)
            if m:
                tok.mark, i = int(m[1]), m.end()
                tok.end = i
        toks.append(tok)
        after_dot = False
    toks.append(Tok("eof", "", n, n))
    return toks


# --------------------------------------------------------------- the parser
#
# Terms are tuples, the first member saying which form.

class Parser:
    def __init__(self, src):
        self.toks, self.at = lex(src), 0

    @property
    def tok(self):
        return self.toks[self.at]

    def peek(self, k=1):
        return self.toks[min(self.at + k, len(self.toks) - 1)]

    def next(self):
        self.at += 1
        return self.toks[self.at - 1]

    def sym(self, text):
        return self.tok.kind in ("sym", "kw") and self.tok.text == text

    def accept(self, text):
        if self.sym(text):
            self.at += 1
            return True
        return False

    def expect(self, text):
        if not self.accept(text):
            raise Fault(f"wanted {text!r}, found {self.tok} at {self.tok.pos}")

    def name(self):
        if self.tok.kind != "name" or self.tok.mark:
            raise Fault(f"wanted a name, found {self.tok}")
        return self.next().text

    # levels
    def level(self):
        parts = [self.level_sum()]
        while self.accept("⊔"):
            parts.append(self.level_sum())
        return parts[0] if len(parts) == 1 else ("max", *parts)

    def level_sum(self):
        level = self.level_atom()
        if self.tok.kind == "name" and self.tok.text == "+":
            self.next()
            level = ("+", level, int(self.next().text))
        return level

    def level_atom(self):
        if self.accept("("):
            level = self.level()
            self.expect(")")
            return level
        if self.tok.kind == "num":
            return int(self.next().text)
        return self.name()

    def levels(self):
        """`{l, l}`, after its `{`."""
        out = [self.level()]
        while self.accept(","):
            out.append(self.level())
        self.expect("}")
        return out

    # terms
    def binder_names(self):
        """The names of `(x y : ...`, the parenthesis included, or None."""
        k = 1
        while self.peek(k).kind == "name" and not self.peek(k).mark:
            k += 1
        if k > 1 and self.peek(k).kind == "sym" and self.peek(k).text == ":":
            return [self.peek(j).text for j in range(1, k)]
        return None

    def term(self):
        if self.accept("λ"):
            binders = []
            while not self.accept("."):
                if self.accept("["):
                    binders.append(("holds", self.term()))
                    self.expect("]")
                elif self.sym("("):
                    names = self.binder_names()
                    if names is None:
                        raise Fault("a binder of a lambda")
                    self.at += len(names) + 2
                    sort = self.next().text
                    if sort not in ("𝕀", "𝔽"):
                        raise Fault("a lambda's binder has a type")
                    self.expect(")")
                    binders += [("var", n, sort) for n in names]
                else:
                    binders.append(("var", self.name(), None))
            return ("lam", binders, self.term())
        if self.accept("let"):
            name = self.name()
            self.expect(":")
            save, self.no_equation = self.no_equation, True
            ty = self.term()
            self.no_equation = save
            self.expect("=")
            val = self.term()
            self.expect("in")
            return ("let", name, ty, val, self.term())
        if self.accept("⟨"):
            names = self.names_to("⟩")
            return ("cube", names, self.term())
        return self.arrow()

    def names_to(self, end):
        names = []
        while not self.accept(end):
            names.append(self.name())
        return names

    def arrow(self):
        names = self.binder_names() if self.sym("(") else None
        if names:
            save = self.at
            self.at += len(names) + 2
            ty = self.term()
            self.expect(")")
            if self.accept("→"):
                return ("pi", names, ty, self.term())
            if self.sym("("):           # `(x : A) (y : B) → C`
                rest = self.arrow()
                if rest[0] == "pi" or rest[0] == "arr":
                    return ("pi", names, ty, rest)
                raise Fault("binders with no arrow")
            if self.sym("["):
                rest = self.arrow()
                return ("pi", names, ty, rest)
            self.at = save
        left = self.product()
        if self.accept("→"):
            return ("arr", left, self.term())
        return left

    def product(self):
        parts = []
        while True:
            names = self.binder_names() if self.sym("(") else None
            if names and len(names) == 1:
                self.at += 3
                ty = self.term()
                self.expect(")")
                parts.append((names[0], ty))
                if not self.accept("×"):
                    if len(parts) == 1:
                        raise Fault("a binder with no arrow")
                    break
                continue
            ty = self.either()
            parts.append((None, ty))
            if not self.accept("×"):
                break
            if self.tok.kind == "kw" and self.tok.text == "λ":
                raise Fault("a lambda as a component")
        return ty if len(parts) == 1 else ("times", parts)

    def either(self):
        parts = [self.both()]
        while self.accept("∨"):
            parts.append(self.both())
        return parts[0] if len(parts) == 1 else ("or", *parts)

    def both(self):
        parts = [self.equation()]
        while self.accept("∧"):
            parts.append(self.equation())
        return parts[0] if len(parts) == 1 else ("and", *parts)

    def equation(self):
        left = self.at_dims()
        if self.sym("=") and not self.no_equation:
            self.next()
            return ("eq", left, self.at_dims())
        return left

    no_equation = False

    def at_dims(self):
        term = self.app()
        while self.accept("@"):
            dims = [self.atom()]
            while self.starts_atom():
                dims.append(self.atom())
            term = ("at", term, dims)
        return term

    def starts_atom(self):
        t = self.tok
        return t.kind in ("name", "num") \
            or t.kind == "sym" and t.text in "([{⊤⊥?" \
            or t.kind == "kw" and t.text in ("record", "𝕀", "𝔽", "elim")

    HEADS = {"Path": "aaa", "PathP": "laa", "in_s": "a", "out_s": "a",
             "coe": "aala", "fcoe": "aala", "the": "aa",
             "V": "aaaa", "vin": "aaaaaa", "vproj": "aaaaa"}

    def app(self):
        t = self.tok
        if t.kind == "kw" and t.text in self.HEADS:
            self.next()
            head = [t.text]
            for want in self.HEADS[t.text]:
                head.append(self.line() if want == "l" else self.atom())
            term = tuple(head)
        elif self.accept("Type"):
            return ("Type", self.level_sum())
        elif self.accept("Υ"):
            raise Cannot("a proposition symbol")
        elif self.accept("Ext"):
            self.expect("(")
            names = self.names_to(".")
            save, self.no_equation = self.no_equation, False
            ty = self.term()
            self.no_equation = save
            self.expect(")")
            term = ("Ext", names, ty, self.faces())
        elif self.accept("Sub"):
            term = ("Sub", self.atom(), self.faces())
        elif self.accept("tcoe"):
            r, s, line = self.atom(), self.atom(), self.line()
            self.expect("⟨")
            index = []
            while not self.accept("⟩"):
                index.append(self.term())
                self.accept(",")
            term = ("tcoe", r, s, line, index, self.atom())
        elif self.accept("hcom"):
            term = ("hcom", self.atom(), self.atom(), self.atom(),
                    self.faces("tube"), self.atom())
        elif self.accept("box"):
            term = ("box", self.atom(), self.atom(), self.atom(),
                    self.faces("side"), self.atom())
        elif self.accept("cap"):
            term = ("cap", self.atom(), self.atom(), self.atom(),
                    self.faces("tube"), self.atom())
        else:
            term = self.atom()
        args = []
        while self.starts_atom():
            args.append(self.atom())
        return ("app", term, args) if args else term

    def line(self):
        """`(i. A)`."""
        self.expect("(")
        name = self.name()
        self.expect(".")
        ty = self.term()
        self.expect(")")
        return (name, ty)

    def faces(self, kind="face"):
        """`[phi ↦ ... | ...]`: (cofibration, name, line's type, term)."""
        self.expect("[")
        save, self.no_equation = self.no_equation, False
        out = []
        while not self.accept("]"):
            phi = self.term()
            self.expect("↦")
            if kind == "tube":
                name = self.name()
                self.expect(".")
                out.append((phi, name, None, self.term()))
            elif kind == "side":
                name, ty = self.line()
                out.append((phi, name, ty, self.term()))
            else:
                out.append((phi, None, None, self.term()))
            if not self.sym("]"):
                self.expect("|")
        self.no_equation = save
        return out

    def level_braces(self):
        """Whether a `{` here begins level arguments."""
        if not self.sym("{"):
            return False
        a, b = self.peek(1), self.peek(2)
        return not (a.kind == "sym" and a.text == "}"
                    or b.kind == "sym" and b.text == ":")

    def atom(self):
        t = self.tok
        term = self.atom_head()
        while self.tok.kind == "proj":
            self.next()
            if self.tok.kind not in ("name", "num"):
                raise Fault("what follows a projection's dot")
            term = ("proj", term, self.next().text)
            if term[1][0] == "name" and self.level_braces():
                self.next()
                term = ("levels", term, self.levels())
        if t.kind == "name" and term[0] == "name" and self.level_braces():
            self.next()
            term = ("levels", term, self.levels())
        return term

    def atom_head(self):
        save, self.no_equation = self.no_equation, False
        try:
            return self.atom_inside()
        finally:
            self.no_equation = save

    def atom_inside(self):
        t = self.next()
        if t.kind == "name":
            return ("proof",) if t.text == "*" and t.end - t.pos == 1 \
                else ("name", t.text, t.mark)
        if t.kind == "num":
            return ("num", t.text)
        if t.text == "(":
            term = self.term()
            self.expect(")")
            return ("paren", term) if term[0] in ("app", "name") else term
        if t.text == "{":
            fields = []
            while not self.accept("}"):
                label = self.next().text
                self.expect(":")
                fields.append((label, self.term()))
                self.accept(";")
            return ("recty", fields)
        if t.text == "record":
            self.expect("{")
            fields = []
            while not self.accept("}"):
                label = self.next().text
                self.expect("=")
                fields.append((label, self.term()))
                self.accept(";")
            return ("rec", fields)
        if t.text == "[":
            if self.accept("]"):
                return ("system", [])
            save = self.at
            phi = self.term()
            if self.accept("]"):
                return ("proves", phi)
            self.at = save - 1
            return ("system", self.faces())
        if t.text in ("⊤", "⊥", "𝕀", "𝔽"):
            return (t.text,)
        if t.text == "?":
            raise Cannot("a hole")
        if t.text == "elim":
            sort = self.name()
            levels = []
            if self.accept("{"):
                levels = [] if self.accept("}") else self.levels()
            return ("elim", sort, levels)
        raise Fault(f"{t} where a term begins")


# ------------------------------------------------------------- names, scope

WORDS = set("""Type -> lambda let the productof product extract ext cube at sub
    in-sub out-sub system coe hcom inst eliminator elim fcoe tcoe V vin vproj
    box cap dim cof holds = and or path path-over com define axiom record data
    data-group target max + : fiber is-contr equiv""".split())
BUILT_IN = {"Fiber": "fiber", "IsContr": "is-contr", "Equiv": "equiv"}


class Bound:
    """A local binder. Those crossed by a name's reach must not capture it."""

    def __init__(self, spelled, proof=False):
        self.spelled, self.proof = spelled, proof
        self.avoid, self.used, self.shown = [], False, None


class Item:
    def __init__(self, spelled, kind, **more):
        self.spelled, self.kind = spelled, kind     # define data record con
        self.shown = None
        self.__dict__.update(more)


class Names:
    """Formica's spelling of each of AnTT's, one table for a file."""

    def __init__(self):
        self.of, self.taken = {}, set(WORDS) | {"_"}

    def __call__(self, spelled):
        if spelled not in self.of:
            name = spelled.replace("'", "*")
            while name in self.taken:
                name += "_"
            self.taken.add(name)
            self.of[spelled] = name
        return self.of[spelled]


def symbol(name):
    if not name or re.search(r"[\s()\";'`,|\[\]{}\\]", name) \
            or re.match(r"#|[+-]?\.?[0-9]", name) or name == ".":
        if "|" in name or "\\" in name:
            raise Cannot("a name with a bar or a backslash")
        return f"|{name}|"
    return name


def normal(level):
    """A level's normal form (LV.2), to tell two equal ones."""
    if isinstance(level, int):
        return level, ()
    if isinstance(level, str):
        return 0, ((level, 0),)
    if level[0] == "+":
        n, parts = normal(level[1])
        return n + level[2], tuple((a, k + level[2]) for a, k in parts)
    n, best = 0, {}
    for m, parts in map(normal, level[1:]):
        n = max(n, m)
        for a, k in parts:
            best[a] = max(best.get(a, 0), k)
    return max([n, *best.values()]), tuple(sorted(best.items()))


class Scope:
    """Local binders, nearest first; None spells a binder that is crossed but
    cannot be meant here. Then the declaration's own types, if in view."""

    def __init__(self, locals=(), own=None, params=(), levels=(),
                 group=None):
        self.locals, self.own, self.params, self.levels, self.group = \
            locals, own, params, levels, group

    def bind(self, spelled, bound):
        return Scope(((spelled, bound),) + self.locals, self.own, self.params,
                     self.levels, self.group)


class Translate:
    def __init__(self):
        self.names, self.items, self.cons = Names(), {}, {}
        self.stage, self.order = "K1", []
        self.bounds = []

    def need(self, stage):
        self.stage = max(self.stage, stage)

    # ---- resolving
    def bound(self, spelled, proof=False):
        b = Bound(spelled, proof)
        self.bounds.append(b)
        return b

    def bindings(self, name, scope):
        """What `name` may mean, nearest first, with the locals crossed."""
        crossed = []
        for spelled, b in scope.locals:
            if spelled == name:
                yield b, list(crossed)
            crossed.append(b)
        if scope.own and name in scope.own:
            yield scope.own[name], crossed
        if name in self.items:
            yield self.items[name], crossed
        elif self.cons.get(name):
            yield self.cons[name], crossed
        if name in BUILT_IN:
            yield BUILT_IN[name], crossed
        if name.startswith("Prim.") and name[5:] in BUILT_IN:
            yield BUILT_IN[name[5:]], crossed

    def resolve(self, name, mark, scope):
        for k, (what, crossed) in enumerate(self.bindings(name, scope)):
            if k == mark:
                break
        else:
            what, crossed = name, [b for _, b in scope.locals]
            if mark:
                raise Cannot("an unbound name with a mark")
            return self.cross(("unbound", name), crossed)
        if isinstance(what, list):
            if len(what) > 1:
                raise Cannot("an ambiguous constructor, which only names decide")
            what = what[0]
        return self.cross(what, crossed)

    def cross(self, what, crossed):
        if isinstance(what, Bound):
            if what.proof:
                raise Cannot("a variable for a proof, which Formica has not")
            what.used = True
        for b in crossed:
            b.avoid.append(what)
        return what

    def sort_at(self, term, scope):
        """The data type that `term`, a bare name, means, or None."""
        if term[0] != "name":
            return None
        for k, (what, crossed) in enumerate(self.bindings(term[1], scope)):
            if k == term[2]:
                if isinstance(what, Item) and what.kind == "data":
                    return what, crossed
                return None
        return None

    def is_prim(self, term, scope):
        return term == ("name", "Prim", 0) \
            and not list(self.bindings("Prim", scope))

    # ---- terms
    def level(self, level):
        if isinstance(level, int):
            return str(level)
        if isinstance(level, str):
            return symbol(self.names(level))
        if level[0] == "+":
            return ["+", self.level(level[1]), str(level[2])]
        return ["max", *map(self.level, level[1:])]

    def constant(self, item, levels):
        if levels is None:
            return item
        return ["inst", item, *map(self.level, levels)]

    def head(self, term, scope):
        """A name, perhaps `X.c`, perhaps at levels: (what, levels)."""
        levels = None
        if term[0] == "levels":
            term, levels = term[1], term[2]
        if term[0] == "name":
            return self.resolve(term[1], term[2], scope), levels
        if term[0] == "proj":
            if self.is_prim(term[1], scope):
                if term[2] in BUILT_IN:
                    return self.cross(BUILT_IN[term[2]],
                                      [b for _, b in scope.locals]), levels
                raise Cannot("a name in the module Prim that is not there")
            sort = self.sort_at(term[1], scope)
            if sort:
                for con in sort[0].group["cons"]:
                    if con.spelled == term[2] and con.sort is sort[0]:
                        return self.cross(con, sort[1]), levels
                return ("unbound", f"{sort[0].spelled}.{term[2]}"), levels
        return None, None

    def application(self, term, args, scope):
        what, levels = self.head(term, scope)
        out = [self.term(a, scope, "arg") for a in args]
        if what is None:
            f = self.term(term, scope)
            if isinstance(f, list) and f and isinstance(f[0], tuple) \
                    and f[0][0] == "apply":
                return [("apply",), *f[1:], *out] if out else f
            return [("apply",), f, *out] if out else f
        if isinstance(what, tuple):         # unbound
            f = ["inst", symbol(self.names(what[1])), *map(self.level, levels)] \
                if levels else symbol(self.names(what[1]))
            return [("apply",), f, *out] if out else f
        if isinstance(what, Bound):
            if levels:
                raise Cannot("level arguments at a variable")
            return [("apply",), what, *out] if out else what
        own = scope.own and isinstance(what, Item) \
            and what.group is scope.group
        if own and (what.kind == "data" or what.dims):
            n = len(scope.params)
            if levels is None and what.kind == "con" and scope.levels:
                raise Cannot("levels left out where Formica has none to write")
            if levels is not None and list(map(normal, levels)) \
                    != list(map(normal, scope.levels)):
                raise Cannot("a type in its own declaration at other levels")
            for p, a in zip(scope.params, args):
                while a[0] == "paren":
                    a = a[1]
                if a[0] != "name" or self.resolve(*a[1:], scope) is not p:
                    raise Cannot(
                        "a type in its own declaration at other parameters")
            if len(args) < n:
                raise Cannot("a type in its own declaration at too few "
                             "parameters")
            out = out[n:]
            return [("apply",), what, *out] if out else what
        f = self.constant(what, levels)
        if isinstance(what, Item) and what.kind == "con" and not what.dims:
            # Its arguments are its own: another application stays outside.
            return [("con",), f, *out] if out else f
        return [("apply",), f, *out] if out else f

    def binders(self, names, scope, sort=None):
        """Bind several names one inside the other."""
        bounds = []
        for n in names:
            b = self.bound(n)
            bounds.append(b)
            scope = scope.bind(None if n == "_" else n, b)
        return bounds, scope

    def cof(self, term, scope):
        return self.term(term, scope, "arg")

    def term(self, t, scope, place="term"):
        kind = t[0]
        if kind == "paren":
            return self.term(t[1], scope, place)
        if kind in ("name", "levels", "proj"):
            what, _ = self.head(t, scope)
            if what is not None or kind != "proj":
                return self.application(t, [], scope)
            return ["extract", self.term(t[1], scope), self.label(t[2])]
        if kind == "app":
            head = t[1]
            if head[0] == "paren":      # `(c t) u`: the inner one is closed
                inner = self.term(head, scope)
                args = [self.term(a, scope, "arg") for a in t[2]]
                if isinstance(inner, list) and inner[0] == ("apply",):
                    return [*inner, *args]
                return [("apply",), inner, *args]
            return self.application(head, t[2], scope)
        if kind == "num":
            if t[1] not in ("0", "1"):
                raise Cannot("a number that is no end of the interval")
            return t[1]
        if kind == "proof":
            return "holds"
        if kind in ("⊤", "⊥", "𝕀", "𝔽"):
            return {"⊤": "#t", "⊥": "#f", "𝕀": "dim", "𝔽": "cof"}[kind]
        if kind == "proves":
            return ["holds", self.cof(t[1], scope)]
        if kind == "eq":
            return ["=", self.term(t[1], scope), self.term(t[2], scope)]
        if kind in ("and", "or"):
            return [kind, *(self.cof(x, scope) for x in t[1:])]
        if kind == "Type":
            return ["Type", self.level(t[1])]
        if kind == "the":
            return ["the", self.term(t[1], scope), self.term(t[2], scope)]
        if kind == "let":
            ty, val = self.term(t[2], scope), self.term(t[3], scope)
            (b,), inner = self.binders([t[1]], scope)
            return ["let", [[b, ":", ty, val]], self.term(t[4], inner)]
        if kind == "lam":
            return self.lam(t, scope)
        if kind == "pi":
            return self.pi(t, scope)
        if kind == "arr":
            left = t[1]
            if left[0] == "proves":
                b = ["holds", self.cof(left[1], scope)]
            else:
                b = ["_", ":", self.term(left, scope)]
            return self.arrow(b, self.term(t[2], scope))
        if kind == "times":
            return ["productof", *self.fields(
                [(str(k), name, ty) for k, (name, ty) in enumerate(t[1])],
                scope)[0]]
        if kind == "recty":
            return ["productof", *self.fields(
                [(label, label, ty) for label, ty in t[1]], scope)[0]]
        if kind == "rec":
            return ["product", *([self.label(f), self.term(x, scope)]
                                 for f, x in t[1])]
        if kind == "Path":
            return ["path", *(self.term(x, scope) for x in t[1:])]
        if kind == "PathP":
            i, ty = self.line(t[1], scope)
            return ["path-over", [i], ty, self.term(t[2], scope),
                    self.term(t[3], scope)]
        if kind == "Ext":
            bounds, inner = self.binders(t[1], scope)
            return ["ext", bounds, self.term(t[2], inner),
                    *self.faces(t[3], inner)]
        if kind == "cube":
            bounds, inner = self.binders(t[1], scope)
            return ["cube", bounds, self.term(t[2], inner)]
        if kind == "at":
            return ["at", self.term(t[1], scope),
                    *(self.term(d, scope) for d in t[2])]
        if kind == "Sub":
            return ["sub", self.term(t[1], scope), *self.faces(t[2], scope)]
        if kind in ("in_s", "out_s"):
            return ["in-sub" if kind == "in_s" else "out-sub",
                    self.term(t[1], scope)]
        if kind == "system":
            return ["system", *self.faces(t[1], scope)]
        if kind in ("coe", "fcoe"):
            if kind == "fcoe":
                self.need("K2b")
            i, ty = self.line(t[3], scope)
            return [kind, self.term(t[1], scope), self.term(t[2], scope), [i],
                    ty, self.term(t[4], scope)]
        if kind == "tcoe":
            self.need("K2b")
            i, ty = self.line(t[3], scope)
            return [kind, self.term(t[1], scope), self.term(t[2], scope), [i],
                    ty, [self.term(e, scope) for e in t[4]],
                    self.term(t[5], scope)]
        if kind in ("hcom", "box", "cap"):
            if kind != "hcom" or t[3][0] == "Type":
                self.need("K3")
            return [kind, *(self.term(x, scope) for x in t[1:4]),
                    self.tubes(t[4], scope), self.term(t[5], scope)]
        if kind in ("V", "vin", "vproj"):
            self.need("K3")
            return [kind, *(self.term(x, scope) for x in t[1:])]
        if kind == "elim":
            item = self.items.get(t[1])
            if item is None or item.kind != "data":
                if item is not None or t[1] in self.cons:
                    raise Cannot("an eliminator of what is no data type")
                return ["eliminator", symbol(self.names(t[1])),
                        *map(self.level, t[2])]
            return ["eliminator", item, *map(self.level, t[2])]
        raise Fault(f"a term of kind {kind}")

    def label(self, text):
        return text if re.fullmatch("0|[1-9][0-9]*", text) \
            else symbol(self.names(text))

    def line(self, line, scope):
        (b,), inner = self.binders([line[0]], scope)
        return b, self.term(line[1], inner)

    def faces(self, faces, scope):
        return [[self.cof(phi, scope), self.term(t, scope)]
                for phi, _, _, t in faces]

    def tubes(self, tubes, scope):
        out = []
        for phi, name, ty, t in tubes:
            phi = self.cof(phi, scope)
            (b,), inner = self.binders([name], scope)
            if ty is None:
                out.append([phi, [b], self.term(t, inner)])
            else:
                out.append([phi, [b], self.term(ty, inner),
                            self.term(t, scope)])
        return out

    def fields(self, fields, scope):
        """Parts of a product or record: `(f T)`, or `(f x T)` by ("part")."""
        out = []
        for label, name, ty in fields:
            ty = self.term(ty, scope)
            b = self.bound(name if name is not None else "_")
            out.append([("part", self.label(label), b), ty])
            scope = scope.bind(name, b)
        return out, scope

    def lam(self, t, scope):
        out = []
        for b in t[1]:
            if b[0] == "holds":
                out.append(["holds", self.cof(b[1], scope)])
                scope = scope.bind("*", self.bound("*", proof=True))
            else:
                (x,), scope = self.binders([b[1]], scope)
                out.append(x if b[2] is None else
                           [x, ":", "dim" if b[2] == "𝕀" else "cof"])
        body = self.term(t[2], scope)
        if isinstance(body, list) and body[0] == "lambda":
            return ["lambda", out + body[1], body[2]]
        return ["lambda", out, body]

    def pi(self, t, scope):
        """Each name's type is read outside the group, but stands within."""
        out, at = [], scope
        if t[2][0] == "proves":         # `(p : [phi]) →`, whose name goes
            proofs = [self.bound(n, proof=True) for n in t[1]]
            phi = self.cof(t[2][1], scope)
            for n, b in zip(t[1], proofs):
                scope = scope.bind(None if n == "_" else n, b)
            body = self.term(t[3], scope)
            for _ in proofs:
                body = self.arrow(["holds", phi], body)
            return body
        for n in t[1]:
            ty = self.term(t[2], at)
            b = self.bound(n)
            out.append([b, ":", ty])
            at = at.bind(None, b)
        # In the result the group's names are meant, the later the nearer.
        inner = scope
        for n, (b, _, _) in zip(t[1], out):
            inner = inner.bind(None if n == "_" else n, b)
        body = self.term(t[3], inner)
        for b in reversed(out):
            body = self.arrow(b, body)
        return body

    @staticmethod
    def arrow(binder, body):
        if isinstance(body, list) and body[0] == "->":
            return ["->", [binder] + body[1], body[2]]
        return ["->", [binder], body]


# -------------------------------------------------------------- declarations

def split(text):
    """The declarations, and the comment lines that stand between them."""
    parts, current, depth = [], None, 0
    for line in text.split("\n"):
        inside = depth > 0
        code = re.sub(r'"[^"]*"', '""', line)
        for m in re.finditer(r"--|\{-|-\}", code):
            if m[0] == "--" and not depth:
                break
            depth += {"{-": 1, "-}": -1}.get(m[0], 0)
        if inside or line.startswith("{-"):
            if current is None or line.startswith("{-") and not inside:
                current = None
                parts.append(("comment", line))
            else:
                current.append(line)
        elif line.startswith("--"):
            current = None
            parts.append(("comment", line[2:]))
        elif not line.strip():
            if current is not None:
                current.append(line)
            else:
                parts.append(("blank", ""))
        elif line[0] != " ":
            current = [line]
            parts.append(("item", current))
        elif current is not None:
            current.append(line)
        else:                       # an indented line after a comment
            for kind, body in reversed(parts):
                if kind == "item":
                    body.append(line)
                    current = body
                    break
    return parts


class File(Translate):
    def __init__(self):
        super().__init__()
        self.waiting = None         # a signature, until its equation

    def declare(self, lines):
        text = "\n".join(lines)
        word = re.match(r"\S+", text)[0]
        if word in ("symbol", "sealed"):
            raise Cannot("a proposition symbol or a sealed constant")
        if word == "data":
            return self.data(lines)
        if word == "record":
            return self.record(lines)
        p = Parser(text)
        axiom = p.accept("axiom")
        name = p.name()
        if not axiom and p.accept("="):
            if self.waiting is None or self.waiting[0] != name:
                raise Fault(f"an equation for {name} with no signature")
            _, levels, ty = self.waiting
            self.waiting = None
            body = p.term()
            self.end(p)
            scope = Scope()
            ty, body = self.term(ty, scope), self.term(body, scope)
            item = self.enter(Item(name, "define", group=None, dims=None))
            return ["define", [item, *map(self.level, levels)], ty, body]
        levels = p.names_to("}") if p.accept("{") else []
        p.expect(":")
        ty = p.term()
        self.end(p)
        if not axiom:
            self.waiting = (name, levels, ty)
            return None
        ty = self.term(ty, Scope())
        item = self.enter(Item(name, "define", group=None, dims=None))
        return ["axiom", [item, *map(self.level, levels)], ty]

    @staticmethod
    def end(p):
        if p.tok.kind != "eof":
            raise Fault(f"{p.tok} after the end, at {p.tok.pos}")

    def enter(self, item):
        self.items[item.spelled] = item
        self.order.append(item)
        return item

    def params(self, p, scope):
        """`(p : T) …`: the binders, and the scope after them."""
        out, meant = [], []
        while p.sym("("):
            names = p.binder_names()
            p.at += len(names) + 2
            ty = p.term()
            p.expect(")")
            at = scope
            these = []
            for n in names:
                t = self.term(ty, at)
                b = self.bound(n)
                these.append(b)
                out.append([b, ":", t])
                at = at.bind(None, b)
            for n, b in zip(names, these):
                scope = scope.bind(None if n == "_" else n, b)
            meant += these
        return out, meant, scope

    def blocks(self, lines):
        """The header, and each line of the body with its continuations."""
        body, head = [], []
        indent = None
        for line in strip_comments("\n".join(lines)).split("\n"):
            code = line.rstrip()
            if not code.strip():
                continue
            depth = len(code) - len(code.lstrip())
            if not body and not (head and re.search(r"\bwhere$",
                                                    head[-1].rstrip())):
                head.append(code)
            elif indent is None or depth == indent:
                indent = depth
                body.append(code)
            else:
                body[-1] += "\n" + code
        return "\n".join(head), body

    def record(self, lines):
        head, body = self.blocks(lines)
        p = Parser(head)
        p.expect("record")
        name = p.name()
        levels = p.names_to("}") if p.accept("{") else []
        params, _, scope = self.params(p, Scope())
        p.expect(":")
        universe = self.term(p.term(), scope)
        p.expect("where")
        self.end(p)
        self.universe(universe)
        fields = []
        for line in body:
            q = Parser(line)
            label = q.next().text
            q.expect(":")
            fields.append((label, label, q.term()))
            self.end(q)
        parts, _ = self.fields(fields, scope)
        item = self.enter(Item(name, "record", group=None, dims=None))
        return ["record", [item, *map(self.level, levels)], params, universe,
                *parts]

    @staticmethod
    def universe(term):
        if not (isinstance(term, list) and term[0] == "Type"):
            raise Cannot("a declaration whose universe is not written as one")

    def data(self, lines):
        head, body = self.blocks(lines)
        p = Parser(head)
        p.expect("data")
        self.need("K2a")
        names = [p.name()]
        while p.accept("|"):
            names.append(p.name())
        shared = len(names) > 1
        levels = p.names_to("}") if p.accept("{") else []
        params, meant, scope = self.params(p, Scope())
        p.expect(":")
        heads = [p.term()]
        while p.accept("|"):
            names.append(p.name())
            p.expect(":")
            heads.append(p.term())
        p.expect("where")
        self.end(p)
        if shared:
            heads = heads * len(names)
        group = {"cons": []}
        sorts, universes = [], []
        for name, ty in zip(names, heads):
            ty = self.term(ty, scope)
            index = []
            if ty[0] == "->":
                index, ty = ty[1], ty[2]
                self.need("K2b")
            self.universe(ty)
            for b in index:
                if len(b) != 3:
                    raise Cannot("an index that is a proof")
            universes.append(ty)
            sorts.append((Item(name, "data", group=group, dims=None), index))
        if any(u != universes[0] for u in universes):
            raise Cannot("types of one declaration in two universes")
        own = {}
        for item, _ in sorts:
            own[item.spelled] = item
        inner = Scope(scope.locals, own, meant, levels, group)
        cons = []
        for line in body:
            q = Parser(line)
            name = q.name()
            q.expect(":")
            ty = q.term()
            self.end(q)
            cons.append(self.constructor(name, ty, inner, group, sorts, own))
        for item, _ in sorts:
            self.enter(item)
        head = map(self.level, levels)
        if len(sorts) == 1:
            item, index = sorts[0]
            return ["data", [item, *head], params, index, universes[0], *cons]
        return ["data-group", [*head], params, universes[0],
                [[item, *index] for item, index in sorts], *cons]

    def constructor(self, name, ty, scope, group, sorts, own):
        faces = self.pull_faces(ty)
        ty, faces = faces
        # The faces are read where the target is.
        shape = self.term_with_faces(ty, faces, scope)
        args, target, faces = shape
        dims = sum(1 for b in args if len(b) == 3 and b[2] == "dim")
        if dims:
            self.need("K2b")
        head, index = target, []
        if isinstance(target, list) and target[0] == ("apply",):
            head, index = target[1], target[2:]
        if not (isinstance(head, Item) and head.group is group
                and head.kind == "data"):
            raise Cannot("a constructor that ends in no type of its declaration")
        con = Item(name, "con", group=group, dims=dims, sort=head)
        group["cons"].append(con)
        self.cons.setdefault(name, []).append(con)
        self.order.append(con)
        if len(sorts) > 1:
            goal = [["target", head, *index]]
        elif index or sorts[0][1]:
            goal = [["target", *index]]
        else:
            goal = []
        return [con, *args, *goal, *faces]

    def pull_faces(self, ty):
        """Take `[phi ↦ m | …]` off the end of a constructor's type."""
        if ty[0] == "pi":
            inner, faces = self.pull_faces(ty[3])
            return ("pi", ty[1], ty[2], inner), faces
        if ty[0] == "arr":
            inner, faces = self.pull_faces(ty[2])
            return ("arr", ty[1], inner), faces
        if ty[0] == "app" and ty[2][-1][0] == "system":
            args = ty[2][:-1]
            return (("app", ty[1], args) if args else ty[1]), ty[2][-1][1]
        return ty, []

    def term_with_faces(self, ty, faces, scope):
        """The fields and dimensions, the target, the faces."""
        self.marker = None

        def put(t, faces=faces):
            # The target becomes a system whose first part is the target, so
            # that both are read in one scope.
            if t[0] == "pi":
                return ("pi", t[1], t[2], put(t[3]))
            if t[0] == "arr":
                return ("arr", t[1], put(t[2]))
            return ("system", [(("⊤",), None, None, t), *faces])
        out = self.term(put(ty), scope)
        args = []
        if out[0] == "->":
            args, out = out[1], out[2]
        return args, out[1][1], out[2:]


def strip_comments(text):
    """The text without its comments, a block one leaving a space."""
    out, i, n = "", 0, len(text)
    while i < n:
        if text[i] == '"':
            end = text.index('"', i + 1) + 1
            out, i = out + text[i:end], end
        elif text.startswith("{-", i):
            depth, i, out = 1, i + 2, out + " "
            while depth:
                m = re.compile(r"\{-|-\}").search(text, i)
                depth, i = depth + (1 if m[0] == "{-" else -1), m.end()
        elif text.startswith("--", i) and (
                not out or out[-1] in " \n" or out[-1] in SINGLE):
            i = text.find("\n", i)
            i = n if i < 0 else i
        else:
            out, i = out + text[i], i + 1
    return out


# -------------------------------------------------------------- the spelling

def name_items(file):
    """An item keeps its name; a constructor whose name others bear is `X.c`."""
    sorts = {}
    for item in file.order:
        if item.kind == "con":
            sorts.setdefault(item.spelled, set()).add(id(item.group))
    for item in file.order:
        if item.shown is None:
            spelled = item.spelled
            if item.kind == "con" and len(sorts[spelled]) > 1:
                spelled = f"{item.sort.spelled}.{spelled}"
            item.shown = file.names(spelled)


def name_bounds(file):
    # Outer binders were made first, so what a binder must avoid has a name.
    for b in file.bounds:
        if b.proof:
            continue                    # nothing can mean it
        if b.spelled == "_" and not b.used:
            b.shown = "_"
            continue
        taken = {shown_name(file, x) for x in b.avoid}
        name = file.names(b.spelled)
        k = 0
        while name in taken:
            k += 1
            name = f"{file.names(b.spelled)}~{k}"
        b.shown = name


def shown_name(file, what):
    if isinstance(what, (Bound, Item)):
        return what.shown
    if isinstance(what, tuple):
        return file.names(what[1])
    return what


def spell(x):
    """An S-expression of strings and lists."""
    if isinstance(x, str):
        return x
    if isinstance(x, (Bound, Item)):
        return symbol(x.shown)
    if x and isinstance(x[0], tuple):
        if x[0][0] == "part":
            _, label, b = x[0]
            # `(f T)` binds `f`, even where nothing means it: so a field whose
            # variable had to be renamed says so, used or not.
            shown, number = symbol(b.shown), label[0].isdigit()
            local = [] if shown == label or number and not b.used else [shown]
            return [label, *local, spell(x[1])]
        return [spell(y) for y in x[1:]]
    return [spell(y) for y in x]


WIDTH = 78


def flat(x):
    return x if isinstance(x, str) else "(" + " ".join(map(flat, x)) + ")"


KEEP = {"define": 2, "lambda": 2, "->": 2, "data": 5, "record": 4,
        "axiom": 2, "let": 2, "data-group": 5, "coe": 1, "hcom": 1}


def pretty(x, column=0):
    one = flat(x)
    if column + len(one) <= WIDTH or isinstance(x, str) or not x:
        return one
    keep = KEEP.get(x[0], 1) if isinstance(x[0], str) else 1
    if not isinstance(x[0], str) or x[0] not in KEEP and len(x[0]) > 12:
        keep = 1
    out, line = "(", column + 1
    pad = column + (2 if isinstance(x[0], str) else 1)
    for k, y in enumerate(x):
        text = flat(y)
        if k == 0:
            text = pretty(y, line)
            out += text
            line = column + 1 + len(text.split("\n")[-1])
        elif k < keep and "\n" not in out and line + 1 + len(text) <= WIDTH:
            out += " " + text
            line += 1 + len(text)
        else:
            out += "\n" + " " * pad + pretty(y, pad)
            line = WIDTH
    return out + ")"


# ---------------------------------------------------------------- the files

def translate(path, verdict):
    text = open(path, encoding="utf-8").read()
    lines = text.split("\n")
    head = {}
    kind = None
    for line in lines[:4]:
        m = re.match(r"-- (expect|nf): (.*)", line)
        if m:
            head[m[1]] = m[2]
    if verdict == "reject":
        m = re.fullmatch(r"reject \[(\w+)\] ?(.*)", head["expect"])
        kind, culprit = m[1], m[2]
        if kind in ("Parse", "MetaInKernel", "AmbiguousName"):
            raise Cannot({"Parse": "about AnTT's own syntax",
                          "MetaInKernel": "a hole",
                          "AmbiguousName": "about AnTT's naming"}[kind])
    if os.path.islink(path):            # AnTT keeps these in third_party/
        raise Cannot("of another origin, with a licence of its own")
    file, out = File(), []
    for what, body in split(text):
        if what == "item":
            item = file.declare(body)
            if item is not None:
                out.append(item)
        elif what == "comment":
            if not re.match(r" (expect|nf): ", body):
                if out and not isinstance(out[-1], str):
                    out.append("")
                out.append(";;" + body.rstrip())
        elif out and out[-1] != "":
            out.append("")
    if file.waiting:
        raise Fault("a signature with no equation")
    nf = None
    if "nf" in head:
        q = Parser(open(path[:-len(".antt")] + ".nf", encoding="utf-8").read())
        nf = q.term()
        file.end(q)
        nf = file.term(nf, Scope())
    name_items(file)
    name_bounds(file)
    first = ";; expect: accept"
    if verdict == "reject":
        shown = [i for i in file.order if i.spelled == culprit]
        if culprit and not shown:
            raise Fault(f"no item {culprit}")
        first = f";; expect: reject {kind}"
        if shown:
            first += " " + symbol(shown[-1].shown)
    result = [first, f";; stage: {file.stage}"]
    if nf is not None:
        item = [i for i in file.order if i.spelled == head["nf"]][-1]
        result.append(f";; nf: {symbol(item.shown)}")
        nf = pretty(spell(nf)) + "\n"
    last = None
    for x in out:
        if isinstance(x, str):
            result.append(x)
        else:
            if last not in (None, "") and not (isinstance(last, str)):
                result.append("")
            result.append(pretty(spell(x)))
        last = x
    return "\n".join(result).rstrip() + "\n", nf, file.stage, kind


def main(source, target):
    stages, left, faults = [], [], 0
    for verdict in ("accept", "reject"):
        for area in sorted(os.listdir(os.path.join(source, verdict))):
            folder = os.path.join(source, verdict, area)
            for name in sorted(os.listdir(folder)):
                if not name.endswith(".core.antt"):
                    continue
                base = name[:-len(".core.antt")]
                where = f"{verdict}/{area}/{base}"
                try:
                    text, nf, stage, kind = translate(
                        os.path.join(folder, name), verdict)
                except Cannot as why:
                    left.append((where, str(why)))
                    continue
                except (Fault, KeyError, IndexError, AttributeError,
                        TypeError) as why:
                    faults += 1
                    print(f"{where}: {type(why).__name__} {why}",
                          file=sys.stderr)
                    continue
                out = os.path.join(target, where)
                os.makedirs(os.path.dirname(out), exist_ok=True)
                open(out + ".formica", "w", encoding="utf-8").write(text)
                if nf is not None:
                    open(out + ".nf", "w", encoding="utf-8").write(nf)
                stages.append((stage, where, kind or "accept"))
    with open(os.path.join(target, "STAGES.tsv"), "w") as f:
        f.write("stage\tfixture\texpected\n")
        f.writelines("\t".join(row) + "\n" for row in sorted(stages))
    with open(os.path.join(target, "LEFT-OUT.tsv"), "w") as f:
        f.write("fixture\treason\n")
        f.writelines("\t".join(row) + "\n" for row in left)
    print(f"{len(stages)} written, {len(left)} left out, {faults} faults")
    return 1 if faults else 0


if __name__ == "__main__":
    sys.setrecursionlimit(1000000)
    threading.stack_size(1 << 29)       # one fixture nests ten thousand deep
    result = []
    thread = threading.Thread(target=lambda: result.append(main(*sys.argv[1:])))
    thread.start()
    thread.join()
    sys.exit(result[0] if result else 1)
