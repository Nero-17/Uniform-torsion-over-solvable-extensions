import s08_2225_cyclicweight

namespace Q473.Cyclic2225
open Matrix LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem mulvecweight
    {E J I : Type*} [Field E] [CharZero E] [IsAlgClosed E]
    [Fintype J] [DecidableEq J]
    (S : LieSubalgebra E (Matrix J J E)) (N : ℕ) (v : J → E) (hv : v ≠ 0)
    (hkill : ∀ x : S, x ∈ derivedSeries E S N → x.val *ᵥ v = 0)
    (M : I → Matrix J J E) (hM : ∀ i, M i ∈ S) :
    ∃ (w : J → E) (μ : I → E), w ≠ 0 ∧
      ∀ i j, (∑ k, M i j k * w k) = μ i * w j := by
  letI : LieRingModule S (J → E) := {
    bracket := fun x u => x.val *ᵥ u
    add_lie := fun x y u => Matrix.add_mulVec x.val y.val u
    lie_add := fun x u z => Matrix.mulVec_add x.val u z
    leibniz_lie := by
      intro x y u
      change x.val *ᵥ (y.val *ᵥ u) =
        (x.val * y.val - y.val * x.val) *ᵥ u + y.val *ᵥ (x.val *ᵥ u)
      rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_add_cancel] }
  let : LieModule E S (J → E) := {
    smul_lie := fun c x u => Matrix.smul_mulVec c x.val u
    lie_smul := fun c x u => Matrix.mulVec_smul x.val c u }
  obtain ⟨χ, w, hw, he⟩ := Q473.Cyclic2225.cyclicweight E S N v hv hkill
  refine ⟨w.val, fun i => χ ⟨M i, hM i⟩, ?_, ?_⟩
  · intro hz
    exact hw (Subtype.ext hz)
  · intro i j
    have h : M i *ᵥ w.val = χ ⟨M i, hM i⟩ • w.val :=
      congrArg Subtype.val (he ⟨M i, hM i⟩)
    exact congrFun h j

end Q473.Cyclic2225

#print axioms Q473.Cyclic2225.mulvecweight
