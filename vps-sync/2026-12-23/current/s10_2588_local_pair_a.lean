import Mathlib

namespace Q473.CE74.Extension2588

/-- A ray in the common real vector space, with its branch retained. -/
def branchRay {B V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : B) (v : V) : B × Set V :=
  (b, {x | ∃ t : ℝ, 0 ≤ t ∧ t • v = x})

/-- Strict transforms in a fan refinement are precisely retained cones.
The index sets here consist of geometric rays, not choices of generators. -/
theorem short_strict_transform {B V : Type*} [AddCommGroup V] [Module ℝ V]
    (base resolution : Set (B × Set V)) (b : B) (v w : V)
    (e : ℝ) (he : 0 < e) (hw : w = e • v)
    (extracted : branchRay b v ∈ base)
    (above : branchRay b w ∈ resolution) :
    branchRay b w = branchRay b v ∧
    branchRay b w ∈ resolution ∩ base ∧
    branchRay b w ∉ resolution \ base ∧
    ∃! r : B × Set V, r ∈ resolution ∧ r = branchRay b v := by
  have same : branchRay b w = branchRay b v := by
    unfold branchRay
    apply Prod.ext
    · rfl
    · change {x : V | ∃ t : ℝ, 0 ≤ t ∧ t • w = x} =
        {x : V | ∃ t : ℝ, 0 ≤ t ∧ t • v = x}
      ext x
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t * e, mul_nonneg ht he.le, by rw [hw, mul_smul]⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t / e, div_nonneg ht he.le, by rw [hw, smul_smul, div_mul_cancel₀ _ he.ne']⟩
  have retained : branchRay b w ∈ base := same.symm ▸ extracted
  exact ⟨same, ⟨above, retained⟩, fun h => h.2 retained,
    branchRay b w, ⟨above, same⟩, fun _ h => h.2.trans same.symm⟩

end Q473.CE74.Extension2588
