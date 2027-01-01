import Tests.Util
open Tests Codec

/-! Tests for decoding into user-defined types, using `DecodeRecord`. -/

inductive Pet
  | Cat
  | Dog
deriving Repr, BEq

structure MyData where
  name : String
  age  : Nat
  pet : Pet
  children : List String
deriving Repr, BEq

structure MyDataF (f : Type → Type) where
  name : f String
  age  : f Nat
  pet : f Pet
  children : f (List String)

instance : Decode Pet where
  decode
    | .Record "Cat" [] => .ok Pet.Cat
    | .Record "Dog" [] => .ok Pet.Dog
    | e => .error s!"Expected Pet, received {e}"

instance : DecodeRecord MyDataF where
  decodeFields fs := {
      name     := decodeField "name" fs,
      age      := decodeField "age" fs,
      pet      := decodeField "pet" fs,
      children := decodeField "children" fs
      }
  collect x := do
    let name ← x.name
    let age  ← x.age
    let pet  ← x.pet
    let children ← x.children
    pure { name, age, pet, children }
  errors x := checkFields x
    [ forget ∘ MyDataF.name
    , forget ∘ MyDataF.age
    , forget ∘ MyDataF.pet
    , forget ∘ MyDataF.children
    ]

-- uses `MyDataF` internally but returns a plain `MyData`
instance : Decode MyData where
  decode e := do
    let p ← decodeRecord (R := MyDataF) "MyData" e
    return { name := p.name, age := p.age, pet := p.pet, children := p.children }

--------------------------------------------------------------------------------

def good := "
MyData {
  name = alice
  children = children
  pet = Cat
  age = 38
}

let alice = \"Alice\"
let children = [ \"Bob\" \"Cathy\" ]
"

#guard succeedsWith
  { name := "Alice", age := 38, pet := .Cat, children := ["Bob", "Cathy"] }
  (parseAndDecode (α := MyData) good)
#guard checkErrors "MyData" MyDataF good == []

-- `age` and `children` are missing, and `pet` has the wrong type
def bad := "MyData { name = \"Alice\" pet = 3 }"

-- decoding stops at the first error; `checkErrors` reports them all
#guard failsWith "missing field: age" (parseAndDecode (α := MyData) bad)
#guard checkErrors "MyData" MyDataF bad ==
  ["missing field: age", "Expected Pet, received 3", "missing field: children"]

-- the wrong record, and input that does not parse
#guard checkErrors "MyData" MyDataF "Other {}" ==
  ["Expected Record type MyData; got type Other"]
#guard checkErrors "MyData" MyDataF "MyData { name = }" == ["malformed expression"]
