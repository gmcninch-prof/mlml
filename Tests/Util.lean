import MLML

/-! Equality instances and helpers shared by the tests. -/

instance : {p : Phase} → BEq (IdPayload p)
  | .Raw      => ⟨fun _ _ => true⟩
  | .Resolved => ⟨fun e _ => Empty.elim e⟩

deriving instance BEq for Field, Expression
deriving instance BEq for TopLevel

namespace Tests

def succeedsWith [BEq α] (expected : α) : Except String α → Bool
  | .ok a    => a == expected
  | .error _ => false

def failsWith (msg : String) : Except String α → Bool
  | .ok _    => false
  | .error e => e == msg

/-- Tokenize `s` and run `p`, returning the result and the unconsumed tokens. -/
def run (p : Parser k α) (s : String) : Except String (α × List Token) :=
  (p (tokenize s)).map fun (a, rest) => (a, rest.val)

/-- `p` parses all of `s`, producing `expected`. -/
def parsesTo [BEq α] (p : Parser k α) (s : String) (expected : α) : Bool :=
  succeedsWith (expected, []) (run p s)

end Tests
