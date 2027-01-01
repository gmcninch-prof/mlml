import Tests.Util
open Tests

/-! Tests for the parsers: source text → raw (unresolved) syntax. -/

--------------------------------------------------------------------------------
-- single-token parsers

#guard parsesTo (parseSymbol .Eq) "=" .Eq
#guard failsWith "nothing to parse" (run (parseSymbol .Eq) "")
#guard failsWith "Expected Token.equals but got Token.comma" (run (parseSymbol .Eq) ",")

#guard parsesTo parseString "\"foo\"" "foo"
#guard parsesTo parseString "foo" "foo"
#guard failsWith "wrong type: Token.natLit 1 is not an string." (run parseString "1")

#guard parsesTo parseNat "42" 42
#guard failsWith "wrong type: Token.ident \"a\" is not a Nat." (run parseNat "a")

#guard parsesTo parseBool "True" true
#guard parsesTo parseBool "False" false
#guard failsWith "wrong type: Token.natLit 1 is not a Bool." (run parseBool "1")

--------------------------------------------------------------------------------
-- atoms

#guard parsesTo parseExpression "\"foo\"" (.StrLit "foo")
#guard parsesTo parseExpression "42" (.NatLit 42)
#guard parsesTo parseExpression "True" (.BoolLit true)
#guard parsesTo parseExpression "False" (.BoolLit false)

-- lower-case names are identifiers; others are records
#guard parsesTo parseExpression "foo" (.Id () "foo")
#guard parsesTo parseExpression "Foo" (.Record "Foo" [])
#guard parsesTo parseExpression "_foo" (.Record "_foo" [])

-- only the tokens of the first expression are consumed
#guard succeedsWith (.NatLit 1, [.natLit 2]) (run parseExpression "1 2")
#guard succeedsWith (.Record "Foo" [], [.natLit 2]) (run parseExpression "Foo 2")

--------------------------------------------------------------------------------
-- lists

#guard parsesTo parseExpression "[]" (.EList [])
#guard parsesTo parseExpression "[1 2 3]" (.EList [.NatLit 1, .NatLit 2, .NatLit 3])
#guard parsesTo parseExpression "[\"a\" b C]"
  (.EList [.StrLit "a", .Id () "b", .Record "C" []])
#guard parsesTo parseExpression "[[1] [] [2 3]]"
  (.EList [.EList [.NatLit 1], .EList [], .EList [.NatLit 2, .NatLit 3]])

-- commas are optional
#guard parsesTo parseExpression "[1, 2, 3]" (.EList [.NatLit 1, .NatLit 2, .NatLit 3])
#guard parsesTo parseExpression "[1, 2 3,]" (.EList [.NatLit 1, .NatLit 2, .NatLit 3])

-- the closing bracket ends the list
#guard succeedsWith (.EList [.NatLit 1], [.natLit 2]) (run parseExpression "[1] 2")

--------------------------------------------------------------------------------
-- records

#guard parsesTo parseExpression "Foo {}" (.Record "Foo" [])
#guard parsesTo parseExpression "Foo { a = 1 b = \"x\" }"
  (.Record "Foo" [.mk "a" (.NatLit 1), .mk "b" (.StrLit "x")])

-- commas are optional
#guard parsesTo parseExpression "Foo { a = 1, b = 2, }"
  (.Record "Foo" [.mk "a" (.NatLit 1), .mk "b" (.NatLit 2)])

-- boolean fields
#guard parsesTo parseExpression "Foo { a = False b = [True] }"
  (.Record "Foo" [.mk "a" (.BoolLit false), .mk "b" (.EList [.BoolLit true])])

-- a field name can be quoted
#guard parsesTo parseExpression "Foo { \"a b\" = 1 }"
  (.Record "Foo" [.mk "a b" (.NatLit 1)])

-- a record with no braces does not swallow the next field
#guard parsesTo parseExpression "Foo { a = Bar b = c }"
  (.Record "Foo" [.mk "a" (.Record "Bar" []), .mk "b" (.Id () "c")])

-- nesting, in both directions
#guard parsesTo parseExpression "Foo { a = Bar { b = [ 1 Baz { c = 2 } ] } d = 3 }"
  (.Record "Foo"
    [ .mk "a" (.Record "Bar"
        [ .mk "b" (.EList [.NatLit 1, .Record "Baz" [.mk "c" (.NatLit 2)]]) ])
    , .mk "d" (.NatLit 3) ])

--------------------------------------------------------------------------------
-- malformed input

#guard failsWith "nothing to parse" (run parseExpression "")
#guard failsWith "malformed expression" (run parseExpression "= 1")
#guard failsWith "malformed expression" (run parseExpression "}")
#guard failsWith "malformed expression" (run parseExpression "[1 }")
#guard failsWith "malformed expression" (run parseExpression "Foo { a = }")
#guard failsWith "nothing to parse" (run parseExpression "Foo { a =")
#guard failsWith "nothing to parse" (run parseExpression "Foo { a")
#guard failsWith "Expected Token.equals but got Token.natLit 1"
  (run parseExpression "Foo { a 1 }")
#guard failsWith "wrong type: Token.natLit 1 is not an string."
  (run parseExpression "Foo { 1 = a }")

-- current behavior: end of input closes any open list or record
#guard parsesTo parseExpression "[1 2" (.EList [.NatLit 1, .NatLit 2])
#guard parsesTo parseExpression "Foo { a = [1" (.Record "Foo" [.mk "a" (.EList [.NatLit 1])])

--------------------------------------------------------------------------------
-- top level

#guard parsesTo parseTopLevel "let a = 1" (.Let "a" (.NatLit 1))
#guard parsesTo parseTopLevel "Foo { a = 1 }" (.Expr (.Record "Foo" [.mk "a" (.NatLit 1)]))
#guard failsWith "nothing to parse" (run parseTopLevel "let")
#guard failsWith "Expected Token.equals but got Token.natLit 1" (run parseTopLevel "let a 1")

#guard parsesTo parseTopLevelList "" []
#guard parsesTo parseTopLevelList "let a = 1 let b = [a] Foo { c = b }"
  [ .Let "a" (.NatLit 1)
  , .Let "b" (.EList [.Id () "a"])
  , .Expr (.Record "Foo" [.mk "c" (.Id () "b")]) ]

-- an extra closing brace is an error
#guard failsWith "malformed expression" (run parseTopLevelList "Foo { a = 1 } }")
