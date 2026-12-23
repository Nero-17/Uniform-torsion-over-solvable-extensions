import Mathlib

namespace Q473.CE74
open Module LinearMap Submodule
open scoped TensorProduct

/-- The scalar corner only needs rank one, even before using idempotence. -/
theorem s06_17671_tensor_corner {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (p : Module.End K V)
    (hp : finrank K (LinearMap.range p) = 1)
    (b : Module.End K (V ⊗[K] V)) :
    ∃ k : K, TensorProduct.map p p * b * TensorProduct.map p p =
      k • TensorProduct.map p p := by
  obtain ⟨u, _, hall⟩ := finrank_eq_one_iff'.mp hp
  let v : V := u.val
  have line (w : V) : ∃ a : K, a • v = p w := by
    obtain ⟨a, ha⟩ := hall (p.rangeRestrict w)
    exact ⟨a, congrArg Subtype.val ha⟩
  let P : Module.End K (V ⊗[K] V) := TensorProduct.map p p
  have image (z : V ⊗[K] V) : ∃ a : K, P z = a • (v ⊗ₜ[K] v) := by
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, zero_smul]⟩
    | add z w hz hw =>
      obtain ⟨a, ha⟩ := hz
      obtain ⟨d, hd⟩ := hw
      exact ⟨a + d, by rw [map_add, ha, hd, add_smul]⟩
    | tmul z w =>
      obtain ⟨a, ha⟩ := line z
      obtain ⟨d, hd⟩ := line w
      refine ⟨a * d, ?_⟩
      change TensorProduct.map p p (z ⊗ₜ[K] w) = _
      rw [TensorProduct.map_tmul, ← ha, ← hd, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', smul_smul, mul_comm d a]
  obtain ⟨k, hk⟩ := image (b (v ⊗ₜ[K] v))
  refine ⟨k, LinearMap.ext fun z => ?_⟩
  change P (b (P z)) = k • P z
  obtain ⟨a, ha⟩ := image z
  rw [ha, map_smul, map_smul, hk, smul_comm a k]

end Q473.CE74
