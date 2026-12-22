import Q473Plus.Effect.FineFrames
import Q473Plus.Effect.MatrixTest
import Q473Plus.Effect.ChartQuant
namespace Q473Plus.Effect.Atlas
open Query MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p n b : ℕ}
structure RegularFrames (R : Type) (p n b : ℕ) where
  chart : Fin b → Query R (Fin n)
  num : Fin b → Fin p → Formula R (Fin n)
  den : Fin b → Fin p → Formula R (Fin n)
namespace RegularFrames
variable (A : RegularFrames R p n b) (c : R → k)
def graph (one : R) : Query R (Fin p ⊕ Fin n) :=
  chartAny one fun j => .both (Query.rename Sum.inr (A.chart j))
    (.atom (matrixAll one fun i =>
      .conj (.neg (.zero ((A.den j i).relabel Sum.inr)))
        (.zero (.sub (.mul (.var (.inl i)) ((A.den j i).relabel Sum.inr))
          ((A.num j i).relabel Sum.inr)))))
noncomputable def value (j : Fin b) (x : Fin n → Ω) (i : Fin p) : Ω :=
  aeval x ((A.num j i).poly c) / aeval x ((A.den j i).poly c)

theorem graph_spec (one : R) (s : Fin p → Ω) (x : Fin n → Ω) :
    holds c (A.graph one) (Sum.elim s x) ↔
      ∃ j, holds c (A.chart j) x ∧ (∀ i, aeval x ((A.den j i).poly c) ≠ 0) ∧
        s = A.value c j x := by
  rw [graph, chartAny_spec]
  apply exists_congr
  intro j
  simp only [holds, holds_rename, matrixAll_spec, Test.holds, Formula.poly,
    map_sub, map_mul, aeval_X, Formula.eval_relabel, sub_eq_zero]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨fun i => (h i).1, funext fun i => (eq_div_iff (h i).1).mpr (h i).2⟩
  · rintro ⟨hd,rfl⟩ i
    exact ⟨hd i, div_mul_cancel₀ _ (hd i)⟩

def toFine (one : R) (valid : Query R (Fin p)) (orbit : Query R (Fin p ⊕ Fin p))
    {T : Type} (point : T → Fin n → Ω) (inj : Function.Injective point)
    (classify : (Fin p → Ω) → T → Prop)
    (exist : ∀ t, holds c valid t ↔ ∃ z, classify t z)
    (equiv : ∀ s t, holds c orbit (Sum.elim s t) ↔ ∃ z, classify s z ∧ classify t z)
    (unique : ∀ t z w, classify t z → classify t w → z = w)
    (cover : ∀ z, ∃ j, holds c (A.chart j) (point z))
    (inside : ∀ j (x : Fin n → Ω), holds c (A.chart j) x → ∃ z, point z = x)
    (unit : ∀ j z, holds c (A.chart j) (point z) →
      ∀ i, aeval (point z) ((A.den j i).poly c) ≠ 0)
    (correct : ∀ j z, holds c (A.chart j) (point z) → classify (A.value c j (point z)) z) :
    FineFrames (Ω := Ω) c valid orbit (A.graph one) where
  T := T
  point := point
  inj := inj
  classify := classify
  exist := exist
  equiv := equiv
  unique := unique
  localize z := by
    obtain ⟨j,h⟩ := cover z
    exact ⟨_, (A.graph_spec c one _ _).mpr ⟨j,h,unit j z h,rfl⟩⟩
  sound s x h := by
    obtain ⟨j,hj,_,rfl⟩ := (A.graph_spec c one s x).mp h
    obtain ⟨z,rfl⟩ := inside j x hj
    exact ⟨z,correct j z hj,rfl⟩
end RegularFrames
end Q473Plus.Effect.Atlas
