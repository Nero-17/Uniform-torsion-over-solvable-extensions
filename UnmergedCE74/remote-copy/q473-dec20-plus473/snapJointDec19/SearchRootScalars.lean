import SearchExtend19Syntax
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {K ι : Type} [Field K]

abbrev ScalarMonomial := ℤ × List ℕ
def readScalar (n : ℕ) : ScalarMonomial :=
  (Encodable.decode (α := ScalarMonomial) n).getD (0,[])

def scalarAtom (n : ℕ) := Encodable.encode ((1,[n]) : ScalarMonomial)
def scalarInteger (z : ℤ) := Encodable.encode ((z,[]) : ScalarMonomial)
def scalarNat (n : ℕ) := scalarInteger n
def scalarSign (n : ℕ) := scalarInteger ((-1)^n)
def scalarProduct (i j : ℕ) :=
  Encodable.encode ((readScalar i).1 * (readScalar j).1, (readScalar i).2 ++ (readScalar j).2)

def scalarValue (c : ℕ → K) (i : ℕ) : K :=
  ((readScalar i).1 : K) * ((readScalar i).2.map c).prod

@[simp] theorem readScalar_encode (x : ScalarMonomial) :
    readScalar (Encodable.encode x) = x := by
  unfold readScalar
  rw [Encodable.encodek]
  rfl

theorem scalarProduct_ok (c : ℕ → K) (i j : ℕ) :
    scalarValue c (scalarProduct i j) = scalarValue c i * scalarValue c j := by
  simp only [scalarProduct,scalarValue,readScalar_encode,Int.cast_mul,List.map_append,List.prod_append]
  ring

theorem scalarNat_ok (c : ℕ → K) (i : ℕ) : scalarValue c (scalarNat i) = i := by
  simp only [scalarValue,scalarNat,scalarInteger,readScalar_encode]
  simp

theorem scalarSign_ok (c : ℕ → K) (i : ℕ) : scalarValue c (scalarSign i) = (-1)^i := by
  simp only [scalarValue,scalarSign,scalarInteger,readScalar_encode]
  simp

def liftEquation (p : EquationCode ι) : EquationCode ι := p.map fun t => (scalarAtom t.1,t.2)

theorem liftEquation_ok (c : ℕ → K) (p : EquationCode ι) :
    decodeEquation (scalarValue c) (liftEquation p) = decodeEquation c p := by
  unfold liftEquation
  induction p with
  | nil => rfl
  | cons t p ih =>
    obtain ⟨a,is⟩ := t
    simp only [List.map_cons,decodeEquation,ih]
    simp only [scalarValue,scalarAtom,readScalar_encode]
    simp

#print axioms liftEquation_ok
end Q473Plus.Effect.FiniteProof.Extend19
