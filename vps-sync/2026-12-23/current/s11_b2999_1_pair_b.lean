import Mathlib

namespace Q473.S11B2999

open IsLocalRing

variable (p : ℕ) [Fact p.Prime] (A : Type*) [Ring A] [Algebra ℤ_[p] A]
  [Module.Finite ℤ_[p] A]

/-- The one-step geometric inverse modulo p suffices by finite generation. -/
theorem radical_bound :
    maximalIdeal ℤ_[p] • (⊤ : Submodule ℤ_[p] A) ≤
      (Ring.jacobson A).restrictScalars ℤ_[p] := by
  refine Submodule.smul_le.mpr ?_
  intro r hr a _
  change r • a ∈ Ring.jacobson A
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  let f := LinearMap.mulRight ℤ_[p] (y * (r • a) + 1)
  have h : (⊤ : Submodule ℤ_[p] A) ≤ LinearMap.range f := by
    apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
      (ringJacobson_eq_maximalIdeal ℤ_[p]).ge
    intro b _
    refine Submodule.mem_sup.mpr ⟨f b, ⟨b, rfl⟩, r • (-(b * y * a)),
      Submodule.smul_mem_smul hr Submodule.mem_top, ?_⟩
    simp only [f, LinearMap.mulRight_apply, mul_add, mul_one, ← mul_assoc,
      mul_smul_comm, smul_neg]
    abel
  obtain ⟨z, hz⟩ := h (show (1 : A) ∈ (⊤ : Submodule ℤ_[p] A) from trivial)
  refine ⟨z, ?_⟩
  change z * (y * (r • a) + 1) = 1 at hz
  rw [mul_add, mul_one, ← mul_assoc] at hz
  rw [hz, sub_self]
  exact zero_mem _

include p in
theorem finite_residual : Finite (A ⧸ Ring.jacobson A) := by
  letI : Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) :=
    Finite.of_injective _ (PadicInt.residueField (p := p)).injective
  letI : Finite (A ⧸ (⊤ : Submodule ℤ_[p] A)) := by infer_instance
  letI : Finite (A ⧸ (maximalIdeal ℤ_[p] • (⊤ : Submodule ℤ_[p] A))) :=
    Submodule.finite_quotient_smul _ Module.Finite.fg_top
  exact Finite.of_surjective _ (Submodule.factor_surjective (radical_bound p A))

variable [TopologicalSpace A] [IsTopologicalRing A] [T2Space A] [ContinuousSMul ℤ_[p] A]

include p in
theorem lift_idempotent (J : Ideal A) [J.IsTwoSided]
    (e : A ⧸ J) (he : e * e = e) :
    ∃ a : A, Ideal.Quotient.mk J a = e ∧ a * a = a := by
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective e
  let q := Ideal.Quotient.mk J
  have hc : IsClosed (J : Set A) :=
    (Submodule.isCompact_of_fg (IsNoetherian.noetherian (J.restrictScalars ℤ_[p]))).isClosed
  letI := Module.Finite.compactSpace ℤ_[p] A
  have closed : IsClosed {x : A | q x = e} := by
    have eq : {x : A | q x = e} = (fun x : A => x - b) ⁻¹' (J : Set A) := by
      ext x
      change Ideal.Quotient.mk J x = e ↔ x - b ∈ J
      rw [← hb, Ideal.Quotient.eq]
    rw [eq]
    exact hc.preimage (continuous_id.sub continuous_const)
  apply exists_idempotent_in_compact_subsemigroup (fun r : A => continuous_id.mul continuous_const)
    {x : A | q x = e} ⟨b, hb⟩ closed.isCompact
  intro x hx y hy
  change q x = e at hx
  change q y = e at hy
  change q (x * y) = e
  rw [map_mul, hx, hy, he]

include p in
theorem semiperfect :
    IsSemisimpleRing (A ⧸ Ring.jacobson A) ∧
      ∀ e : A ⧸ Ring.jacobson A, e * e = e →
        ∃ a : A, Ideal.Quotient.mk (Ring.jacobson A) a = e ∧ a * a = a := by
  letI := finite_residual p A
  letI : IsArtinianRing (A ⧸ Ring.jacobson A) := isArtinian_of_finite
  exact ⟨IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson A),
    lift_idempotent p A _⟩

end Q473.S11B2999
