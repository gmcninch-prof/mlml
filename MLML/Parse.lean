--
-- Time-stamp: <2026-12-31 Thu 09:09 EST - george@valhalla>
--

import MLML.Tokens
import MLML.Expression


/- BNF
file    ::= binding*
binding ::= ident '=' expr
expr    ::= record | list | strLit | natLit | ident | constructor
field   ::= ident '=' expr
fields  ::= '{' field* '}'
list    ::= '[' (expr (',' expr)*)? ']'
record  ::= ident fields
-/

inductive Symbol where
  | LBracket | RBracket | LBrace | RBrace | Comma |Eq
deriving Repr, BEq

def symbolToken : Symbol -> Token
  | .LBracket => Token.lbracket
  | .RBracket => Token.rbracket
  | .LBrace => Token.lbrace
  | .RBrace => Token.rbrace
  | .Comma => Token.comma
  | .Eq => Token.equals

-- the parser

abbrev Parser (k : Nat) (α : Type) :=
  (toks : List Token) → Except String (α × {r : List Token // r.length + k ≤ toks.length})


def noFuel : String := "parser error: input too deeply nested"

def isLower (s : String) : Bool :=
  match s.toList with
  | c :: _ => c.isLower
  | [] => false

-- instance : Monad Parser where
--   pure a := fun toks => Except.ok (a, toks)
--   bind p f := fun toks => do
--     let (a, toks') ← p toks
--     f a toks'

-- instance : MonadExcept String Parser where
--   throw e := fun _ => Except.error e
--   tryCatch p f := fun toks =>
--     match p toks with
--     | Except.error e => f e toks
--     | ok => ok

-- instance : Alternative Parser where

--   failure := fun _ => Except.error "failure"
--   orElse p q := fun toks =>
--     match p toks with
--     | Except.error _ => q () toks
--     | ok => ok

def parseSymbol (sym:Symbol) : Parser 1 Symbol :=
  let stok := symbolToken sym
  fun toks =>
    match toks with
    | [] => Except.error "nothing to parse"
    | tok :: rest =>
      if tok == stok then
        Except.ok (sym, ⟨ rest, by grind ⟩ )
      else
        Except.error s!"Expected {reprStr stok} but got {reprStr tok}"

def parseString : Parser 1 String :=
  fun toks =>
  match toks with
  | [] => Except.error "nothing to parse"
  | tok :: rest => match tok with
    | Token.strLit s => Except.ok (s, ⟨rest, by grind⟩)
    | Token.ident s => Except.ok (s, ⟨rest, by grind⟩)
    | _ => Except.error s!"wrong type: {reprStr tok} is not an string."

def parseNat : Parser 1 Nat :=
  fun toks =>
  match toks with
  | [] => Except.error "nothing to parse"
  | tok :: rest => match tok with
    | Token.natLit n => Except.ok (n,⟨rest, by grind⟩)
    | _ => Except.error s!"wrong type: {reprStr tok} is not a Nat."


def parseBool : Parser 1 Bool :=
  fun toks =>
  match toks with
  | [] => Except.error "nothing to parse"
  | tok :: rest => match tok with
    | Token.boolLit b => Except.ok (b,⟨rest, by grind⟩)
    | _ => Except.error s!"wrong type: {reprStr tok} is not a Bool."


--------------------------------------------------------------------------------

def wrap {j k : Nat} {s toks : List Token} {α β : Type} (f : α → β)
    (res : Except String (α × {r : List Token // r.length + j ≤ s.length}))
    (h : s.length + k ≤ toks.length + j := by grind) :
    Except String (β × {r : List Token // r.length + k ≤ toks.length}) :=
  match res with
  | .ok (a, ⟨r, _⟩) => .ok (f a, ⟨r, by grind⟩)
  | .error e => .error e


/-
Termination: every recursive call decreases (toks.length, rank) lexicographically.

Most calls come after a token has been consumed, so `toks.length` drops.
The exceptions are the list parsers, which pass their whole input to an item parser:
    parseFields → parseField,   parseExpressionList → parseExpression
There the length is unchanged and the rank drops instead.

Rule: a parser may call another on the *same* tokens only if its own rank is higher.
-/
abbrev itemRank : Nat := 0
abbrev listRank : Nat := 1

--------------------------------------------------------------------------------
mutual

def parseField : Parser 1 (Field .Raw) := fun toks => do
  let (id, rest) ← parseString toks
  let (_, rest) ← parseSymbol .Eq rest
  wrap (Field.mk id) (parseExpression rest)
termination_by toks => (toks.length, itemRank)

def parseFields (acc : List (Field .Raw)) : Parser 0 (List (Field .Raw)) := fun toks =>
  match toks with
  | [] => .ok (acc.reverse, ⟨[], by simp⟩)
  | .rbrace :: rest => .ok (acc.reverse, ⟨rest, by simp⟩)
  | .comma :: rest => wrap id (parseFields acc rest)
  | toks => do
    let (field, rest) ← parseField toks
    wrap id (parseFields (field :: acc) rest)
termination_by toks => (toks.length, listRank)


def parseExpressionList (acc : List (Expression .Raw)) : Parser 0 (List (Expression .Raw)) := fun toks =>
  match toks with
  | [] => .ok (acc.reverse, ⟨[], by simp⟩)
  | .rbracket :: rest => .ok (acc.reverse, ⟨rest, by simp⟩)
  | .comma :: rest => wrap id (parseExpressionList acc rest)
  | toks => do
    let (expr, rest) ← parseExpression toks
    wrap id (parseExpressionList (expr :: acc) rest)
termination_by toks => (toks.length, listRank)


def parseExpression : Parser 1 (Expression .Raw) := fun toks =>
  match toks with
  | [] => .error "nothing to parse"
  | .strLit s :: rest => .ok (.StrLit s, ⟨rest, by simp⟩)
  | .natLit n :: rest => .ok (.NatLit n, ⟨rest, by simp⟩)
  | .lbracket :: rest => wrap .EList (parseExpressionList [] rest)
  | .ident ident :: rest =>
    -- uncapitalized: an identifier
    if isLower ident then .ok (.Id () ident, ⟨rest, by simp⟩)
    -- capitalized: a record, possibly with no fields
    else match rest with
      | .lbrace :: rest' => wrap (.Record ident) (parseFields [] rest')
      | rest => .ok (.Record ident [], ⟨rest, by simp⟩)
  | _ => .error "malformed expression"
termination_by toks => (toks.length, itemRank)

end
--------------------------------------------------------------------------------



def parseTopLevel : Parser 1 TopLevel := fun toks =>
  match toks with
    | [] => Except.error "nothing to parse"
    | .ident "let" :: rest => do
      let (.mk id rexpr,rest')  ← parseField rest
      .ok (TopLevel.Let id rexpr,⟨rest',by grind⟩)
    | toks => wrap .Expr (parseExpression toks)

def parseTopLevelList : Parser 0 (List TopLevel) := fun toks =>
  match toks with
  | [] => .ok ([], ⟨[], by simp⟩)
  | toks => do
    let (tl, rest) ← parseTopLevel toks
    wrap (tl :: ·) (parseTopLevelList rest)
termination_by toks => toks.length
