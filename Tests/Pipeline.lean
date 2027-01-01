import Tests.Util
open Tests

/-! Tests for the whole pipeline: parsing, resolving `let`s, and decoding. -/

/-- `s` resolves to `expected`. -/
def resolvesTo (s : String) (expected : Expression .Resolved) : Bool :=
  succeedsWith expected (expressionFromString s)

#guard resolvesTo "Foo { a = 1 }" (.Record "Foo" [.mk "a" (.NatLit 1)])

--------------------------------------------------------------------------------
-- let bindings

#guard resolvesTo "let a = 1 a" (.NatLit 1)

-- substitution inside lists and records
#guard resolvesTo "let a = 1 Foo { b = [a Bar { c = a }] }"
  (.Record "Foo" [.mk "b" (.EList [.NatLit 1, .Record "Bar" [.mk "c" (.NatLit 1)]])])

-- a field name is not replaced by a binding with the same name
#guard resolvesTo "let a = 1 Foo { a = a }" (.Record "Foo" [.mk "a" (.NatLit 1)])

-- bindings can follow the expression
#guard resolvesTo "a let a = 1" (.NatLit 1)

-- a binding can use earlier bindings, but not later ones
#guard resolvesTo "let a = 1 let b = [a] b" (.EList [.NatLit 1])
#guard failsWith "Identifier a not found" (expressionFromString "let b = [a] let a = 1 b")
#guard failsWith "Identifier a not found" (expressionFromString "let a = a a")

-- the last binding of a name wins, except in bindings that precede it
#guard resolvesTo "let a = 1 let a = 2 a" (.NatLit 2)
#guard resolvesTo "let a = 1 let b = a let a = 2 [a b]" (.EList [.NatLit 2, .NatLit 1])

--------------------------------------------------------------------------------
-- errors

#guard failsWith "Identifier a not found" (expressionFromString "Foo { b = a }")
#guard failsWith "No expression found" (expressionFromString "")
#guard failsWith "No expression found" (expressionFromString "let a = 1")
#guard failsWith "Multiple expressions found" (expressionFromString "1 2")

--------------------------------------------------------------------------------
-- larger examples

#guard resolvesTo "
let c = Test {
    a = 1
    b = 2
    c = \"3\"
  }

Test {
  a = 1   ; a comment
  b = 2
  c = c
}"
  (.Record "Test"
    [ .mk "a" (.NatLit 1)
    , .mk "b" (.NatLit 2)
    , .mk "c" (.Record "Test"
        [.mk "a" (.NatLit 1), .mk "b" (.NatLit 2), .mk "c" (.StrLit "3")]) ])

-- the inner record is missing its opening brace
#guard failsWith "malformed expression" (expressionFromString "
Test {
  a = 1
  b = 2
  c = Test
    a = 1
    b = 2
    c = \"3\"
  }
}")

--------------------------------------------------------------------------------
-- decoding

#guard succeedsWith 42 (parseAndDecode (α := Nat) "42")
#guard succeedsWith true (parseAndDecode (α := Bool) "True")
#guard succeedsWith ["a", "b"] (parseAndDecode (α := List String) "let x = \"b\" [\"a\" x]")
#guard failsWith "missing field: b" (do
  match ← expressionFromString "Foo { a = 1 }" with
  | .Record _ fs => Codec.decodeField (α := Nat) "b" fs
  | _ => .error "not a record")

-- `Option` values are written as records `None` and `Some { val = ... }`
#guard succeedsWith none (parseAndDecode (α := Option Nat) "None")
#guard succeedsWith (some 1) (parseAndDecode (α := Option Nat) "Some { val = 1 }")
#guard succeedsWith [some true, none]
  (parseAndDecode (α := List (Option Bool)) "[Some { val = True } None]")
#guard failsWith "missing field: val" (parseAndDecode (α := Option Nat) "Some {}")
