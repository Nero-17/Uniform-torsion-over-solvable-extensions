import Q473Plus.Effect.BoxSpan
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query
variable {R K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

structure BoxChart (R : Type) where
  l : ℕ
  n : ℕ
  m : ℕ
  base : Query R (Fin l)
  g : Fin m → Formula (R ⊕ Fin l) (Fin n)

namespace BoxChart
variable (A : BoxChart R)
def boxTerm (one : R) (n D j : ℕ) : Formula R (Fin n) :=
  if h : j < D ^ n then exponentBox one n D ⟨j,h⟩ else .coeff one

def testData (one : R) (d : ℕ) : FibreTestData R d :=
  ⟨A.l,A.n,A.m,A.base,A.g,fun j => boxTerm (.inl one) A.n (Nat.unpair d).1 j.val⟩

def boundedEquations (c : R → K) (Ω : Type) [Field Ω] [Algebra K Ω] (D : ℕ) : Prop :=
  ∀ z : Fin A.l → Ω, holds c A.base z →
    let I := Ideal.span (Set.range fun j => (A.g j).poly (familyCoeff c z))
    ∀ i : Fin A.n, ∃ f : Polynomial Ω, f.Monic ∧ f.natDegree ≤ D ∧
      Polynomial.aeval (Ideal.Quotient.mkₐ Ω I (MvPolynomial.X i)) f = 0

theorem terminal (c : R → K) (one : R) (hc : c one = 1) (D : ℕ)
    (bounded : A.boundedEquations c Ω D) :
    (A.testData one (Nat.pair D (D^A.n))).spans c Ω := by
  intro z hz
  let I := Ideal.span (Set.range fun j => (A.g j).poly (familyCoeff c z))
  choose f hmonic hdeg hroot using bounded z hz
  apply top_unique
  refine le_trans (box_span (familyCoeff c z) (.inl one) (by simp [familyCoeff,hc])
    D I f hmonic hroot hdeg).ge (Submodule.span_mono ?_)
  rintro _ ⟨j,rfl⟩
  let i : Fin (Nat.pair D (D^A.n)) := ⟨j.val,j.isLt.trans_le (Nat.right_le_pair _ _)⟩
  refine ⟨i,?_⟩
  simp only [testData,i,Nat.unpair_pair]
  simp only [boxTerm, dite_eq_left j.isLt]
  rfl
end BoxChart
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
