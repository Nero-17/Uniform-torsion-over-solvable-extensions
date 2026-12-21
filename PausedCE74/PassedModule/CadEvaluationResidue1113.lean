import CadPrincipalDegreeTower

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

variable {A : Type*} [CommRing A] [Algebra ℚ A] {L : Type} [Field L] [NumberField L]

noncomputable def evaluationResidue1113 (v : A →ₐ[ℚ] L) : IntermediateField ℚ L where
  toSubalgebra := v.range
  inv_mem' := by
    intro x hx
    by_cases h : x = 0
    · rw [h, inv_zero]
      exact v.range.zero_mem
    let m := Algebra.lmul ℚ ↥v.range (⟨x,hx⟩ : v.range)
    have inj : Function.Injective m := by
      intro y z hyz
      apply Subtype.ext
      exact mul_left_cancel₀ h (show x * (y : L) = x * (z : L) from
        congrArg (fun a : v.range => (a : L)) hyz)
    obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp inj) 1
    have eq : x * (y : L) = 1 := congrArg (fun a : v.range => (a : L)) hy
    have e : (y : L) = x⁻¹ := mul_left_cancel₀ h (eq.trans (mul_inv_cancel₀ h).symm)
    rw [← e]
    exact y.property

noncomputable def evaluationToResidue1113 (v : A →ₐ[ℚ] L) :
    A →ₐ[ℚ] evaluationResidue1113 v :=
  v.codRestrict (evaluationResidue1113 v).toSubalgebra (fun x => ⟨x, rfl⟩)

theorem evaluation_surjective1113 (v : A →ₐ[ℚ] L) :
    Function.Surjective (evaluationToResidue1113 v) := by
  intro y
  obtain ⟨x, hx⟩ := (show ∃ x, v x = y.val from y.property)
  exact ⟨x, Subtype.ext hx⟩

set_option maxHeartbeats 1200000 in
theorem evaluation_member_degree1113 {g d : ℕ} (i : Member g d) (v : A →ₐ[ℚ] i.K) :
    Function.Surjective (evaluationToResidue1113 v) ∧
    RingHom.ker (evaluationToResidue1113 v).toRingHom = RingHom.ker v.toRingHom ∧
    Module.finrank ℚ (evaluationResidue1113 v) *
      Module.finrank (evaluationResidue1113 v) i.K = Module.finrank ℚ i.K ∧
    Module.finrank ℚ (evaluationResidue1113 v) ≤ d ∧
      Module.finrank (evaluationResidue1113 v) i.K ≤ d := by
  have ht := Module.finrank_mul_finrank ℚ ↥(evaluationResidue1113 v) i.K
  refine ⟨evaluation_surjective1113 v, ?_, ht, ?_, ?_⟩
  · exact (cad_ker_comp_field25 (evaluationToResidue1113 v).toRingHom
      (evaluationResidue1113 v).val.toRingHom).symm
  · exact (Nat.le_mul_of_pos_right _ (Module.finrank_pos (R := ↥(evaluationResidue1113 v))
      (M := i.K))).trans (ht.le.trans i.degree)
  · exact (Nat.le_mul_of_pos_left _ (Module.finrank_pos (R := ℚ)
      (M := ↥(evaluationResidue1113 v)))).trans (ht.le.trans i.degree)

end Q473Plus.Cad
