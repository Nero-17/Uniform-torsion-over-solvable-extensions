import Mathlib

namespace Q473.CE74

/-- Over the extended field, normalize a trace pairing witness inside E. -/
theorem trace_one_of_rank_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V]
    (E : Subalgebra K (Module.End K V))
    (nd : ∀ a : E, (∀ b : E, LinearMap.trace K V
      ((a : Module.End K V) * (b : Module.End K V)) = 0) → a = 0)
    (x : E) (hx : Module.finrank K (LinearMap.range (x : Module.End K V)) = 1) :
    ∃ y : E, LinearMap.trace K V
      ((x : Module.End K V) * (y : Module.End K V)) = 1 := by
  have h : ¬ ∀ b : E, LinearMap.trace K V
      ((x : Module.End K V) * (b : Module.End K V)) = 0 := by
    intro hz
    have he := nd x hz
    have hzero : (x : Module.End K V) = 0 := by simpa using congrArg (fun a : E => (a : Module.End K V)) he
    have hr : LinearMap.range (x : Module.End K V) = ⊥ :=
      LinearMap.range_eq_bot.mpr hzero
    rw [hr] at hx
    simp at hx
  obtain ⟨b, hb⟩ := not_forall.mp h
  let c := LinearMap.trace K V ((x : Module.End K V) * (b : Module.End K V))
  refine ⟨c⁻¹ • b, ?_⟩
  change LinearMap.trace K V ((x : Module.End K V) *
    (c⁻¹ • (b : Module.End K V))) = 1
  rw [mul_smul_comm, map_smul, smul_eq_mul]
  exact inv_mul_cancel₀ hb

end Q473.CE74
