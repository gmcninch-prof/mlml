import Tests.Util

/-! Tests for `tokenize`. -/

-- empty input and whitespace
#guard tokenize "" == []
#guard tokenize " \t\n " == []

-- punctuation
#guard tokenize "{}[],:=" ==
  [.lbrace, .rbrace, .lbracket, .rbracket, .comma, .colon, .equals]

-- string literals
#guard tokenize "\"foo\"" == [.strLit "foo"]
#guard tokenize "\"\"" == [.strLit ""]
#guard tokenize "\"a { b = 1 } ; c\"" == [.strLit "a { b = 1 } ; c"]
#guard tokenize "\"a\"\"b\"" == [.strLit "a", .strLit "b"]

-- numbers
#guard tokenize "42" == [.natLit 42]
#guard tokenize "007" == [.natLit 7]
#guard tokenize "1 2" == [.natLit 1, .natLit 2]
#guard tokenize "12ab" == [.natLit 12, .ident "ab"]

-- booleans are capitalized
#guard tokenize "True False" == [.boolLit true, .boolLit false]
#guard tokenize "true false" == [.ident "true", .ident "false"]
#guard tokenize "Truest" == [.ident "Truest"]

-- identifiers
#guard tokenize "foo" == [.ident "foo"]
#guard tokenize "_foo1" == [.ident "_foo1"]
#guard tokenize "a:b-c.d_e+f" == [.ident "a:b-c.d_e+f"]

-- whitespace is optional around punctuation
#guard tokenize "id = \"foo\"" == [.ident "id", .equals, .strLit "foo"]
#guard tokenize "id=\"foo\"" == tokenize "id = \"foo\""
#guard tokenize "A{x=1}" == tokenize "A {\n  x = 1\n}"

-- comments run from `;` to the end of the line, and are dropped
#guard tokenize "; comment" == []
#guard tokenize "a ; comment = 1\nb" == [.ident "a", .ident "b"]
#guard tokenize "a;comment\nb" == [.ident "a", .ident "b"]

-- current behavior: unknown characters are skipped,
-- and an unterminated string is dropped
#guard tokenize "a @ -5" == [.ident "a", .natLit 5]
#guard tokenize "a \"foo" == [.ident "a"]
