--
-- Time-stamp: <2026-12-30 Wed 14:40 EST - george@valhalla>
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

--------------------------------------------------------------------------------
mutual

def parseField : Parser 1 (Field .Raw) := fun toks => do
  let (id, toks') ← parseString toks
  let (_, toks'') ← parseSymbol .Eq toks'
  let (expr, toks''') ← parseExpression toks''
  wrap (Field.mk id) (parseExpression toks'')

  termination_by toks => (toks.length,0)

def parseFields (acc : List (Field .Raw))
    : Parser 0 (List (Field .Raw)) := fun toks =>
  match toks with
  | [] => .ok (acc.reverse, ⟨[], by simp⟩)
  | Token.rbrace :: rest => Except.ok (acc.reverse, ⟨rest, by simp⟩)
  | Token.comma :: rest => wrap id (parseFields acc rest)
  | ts => do
    let (f, toks') ← parseField ts
    wrap id (parseFields (f :: acc) toks')

  termination_by toks => (toks.length,1)

def parseExpressionList (acc : List (Expression .Raw))
    : Parser 0 (List (Expression .Raw)) := fun toks =>
  match toks with
    | [] => .ok (acc.reverse, ⟨[], by simp⟩)
    | Token.rbracket :: rest => Except.ok (acc.reverse, ⟨rest, by grind⟩)
    | Token.comma :: rest => do
      let (r,toks) ← parseExpressionList acc rest
      Except.ok (r,⟨toks, by grind⟩)
    | toks => do
      let (expr, toks') ← parseExpression toks
      let (r,rest) ← parseExpressionList (expr :: acc) toks'
      pure (r,⟨rest, by grind⟩)

  termination_by toks => (toks.length,1)

def parseExpression : Parser 1 (Expression .Raw) := fun toks =>
  match toks with
  | [] => Except.error "nothing to parse"
  | tok :: rest  => match tok with
    | Token.strLit s => Except.ok (Expression.StrLit s, ⟨rest, by grind⟩)
    | Token.natLit n => Except.ok (Expression.NatLit n, ⟨rest, by grind⟩)
    | Token.lbracket => wrap .EList (parseExpressionList [] rest)
    | Token.ident ident =>
       -- uncapitilized Token.ident → Expression.Id
      if isLower ident then
        Except.ok (Expression.Id () ident, ⟨rest, by grind⟩)
       -- capitalized Token.ident → Expression.Record
      else
        match rest with
        | [] => Except.ok (Expression.Record ident [], ⟨[], by simp⟩)
        | tok' :: rest' =>
          match tok' with
          | Token.lbrace => wrap (Expression.Record ident) (parseFields [] rest')
          | _ => Except.ok (Expression.Record ident [], ⟨tok'::rest', by grind⟩)
    | _ => Except.error "malformed expression"

  termination_by toks => (toks.length,0)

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
 | [] => .ok ([],⟨[],by simp⟩)
 | toks => do
    let (tl, rest) ← parseTopLevel toks
    let (tls, rest') ← parseTopLevelList rest
    .ok (tl :: tls, ⟨rest', by grind⟩)
termination_by toks => toks.length
