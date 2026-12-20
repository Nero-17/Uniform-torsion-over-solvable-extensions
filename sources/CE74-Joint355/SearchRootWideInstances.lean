import CommonWide
namespace Q473Plus.Effect.FiniteProof
variable {I : Type} (J : I → Type) {D : ℕ}
set_option synthInstance.maxSize 5000

def baseIndexDecidableEq (x : WidthKey I D) : DecidableEq (baseIndex x) := by
  cases x <;> simp only [baseIndex] <;> infer_instance

def pointIndexDecidableEq [dj : ∀ i, DecidableEq (J i)] (x : WidthKey I D) :
    DecidableEq (pointIndex J x) := by
  cases x with
  | inl a =>
    letI : DecidableEq (J a.1) := dj a.1
    simp only [pointIndex]
    infer_instance
  | inr w =>
    simp only [pointIndex]
    infer_instance

def wideDecidableEq (D : ℕ) [DecidableEq I] [∀ i, DecidableEq (J i)] :
    DecidableEq (wideNode J D) := by
  letI : ∀ x : WidthKey I D, DecidableEq (wideTables J x) := fun x => by
    letI := baseIndexDecidableEq x
    letI := pointIndexDecidableEq J x
    unfold wideTables Extend19.EquationCode
    infer_instance
  unfold wideNode WidthKey
  infer_instance

def baseIndexEncodable (x : WidthKey I D) : Encodable (baseIndex x) := by
  cases x <;> simp only [baseIndex] <;> infer_instance

def pointIndexEncodable [ej : ∀ i, Encodable (J i)] (x : WidthKey I D) :
    Encodable (pointIndex J x) := by
  cases x with
  | inl a =>
    letI : Encodable (J a.1) := ej a.1
    simp only [pointIndex]
    infer_instance
  | inr w =>
    simp only [pointIndex]
    infer_instance

def wideEncodable (D : ℕ) [Encodable I] [∀ i, Encodable (J i)] :
    Encodable (wideNode J D) := by
  letI : ∀ x : WidthKey I D, Encodable (wideTables J x) := fun x => by
    letI := baseIndexEncodable x
    letI := pointIndexEncodable J x
    unfold wideTables Extend19.EquationCode
    infer_instance
  unfold wideNode WidthKey
  infer_instance

def baseIndexFinite (x : WidthKey I D) : Finite (baseIndex x) := by
  cases x <;> simp only [baseIndex] <;> infer_instance

def pointIndexFinite [fj : ∀ i, Finite (J i)] (x : WidthKey I D) :
    Finite (pointIndex J x) := by
  cases x with
  | inl a =>
    letI : Finite (J a.1) := fj a.1
    simp only [pointIndex]
    infer_instance
  | inr w =>
    simp only [pointIndex]
    infer_instance

#print axioms wideDecidableEq
#print axioms wideEncodable
end Q473Plus.Effect.FiniteProof
