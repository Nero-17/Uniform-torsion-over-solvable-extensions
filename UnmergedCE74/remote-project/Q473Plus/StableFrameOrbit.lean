import Q473Plus.GeometricMarkings
open Q473Plus.Effect.KernelPoint Q473.Main Q473.Fields Q473.Variety Q473.ModelBridge Q473.DepthBridge Matrix CategoryTheory
namespace Q473Plus
variable {K : Type} [Field K] [NumberField K] {m : ℕ} (A : AbelianVariety K)
local notation "V₃" => (Fin (2*m) → ZMod 3)
local notation "F₃" => Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3)
local notation "T₃" => sections A 3 1 (geometricSpec K)
set_option maxHeartbeats 2000000 in
theorem stable_frame_orbit (analytic : GeometricUniformisation) (dim : A.dim = m) :
    ∃ (a : V₃ ≃+ T₃) (w : F₃ → AlgebraicClosure K),
      (∀ u, (∀ x, w (x*u) = w x) → u = 1) ∧
      ∀ s : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K, ∃! u : F₃,
        (∀ z, a (u.val *ᵥ z) = (specAction s ≫
          (show geometricSpec K ⟶ torsionScheme A 3 1 from a z))) ∧
        ∀ x, s (w x) = w (x*u⁻¹) := by
  obtain ⟨ρ,ho,e,act⟩ := three_frame analytic A dim
  obtain ⟨_,w,free,change,gal⟩ := free_level_three A analytic dim
  let k := kernelAddEquiv A 3 1 (geometricSpec K)
  let a := (k.trans e).symm
  refine ⟨a,w a,free a,?_⟩
  intro s
  let b := ((Matrix.GeneralLinearGroup.toLin (ρ s)).toLinearEquiv.toAddEquiv).trans a
  have eq (z : V₃) : b z = (specAction s ≫
      (show geometricSpec K ⟶ torsionScheme A 3 1 from a z)) := by
    apply (k.trans e).injective
    change (k.trans e) (a ((ρ s).val *ᵥ z)) = _
    rw [show (k.trans e) (a ((ρ s).val *ᵥ z)) = (ρ s).val *ᵥ z from
      (k.trans e).apply_symm_apply _]
    have h := act s (k (a z)) (k (specAction s ≫
      (show geometricSpec K ⟶ torsionScheme A 3 1 from a z))) (kernel_galois A 3 1 s (a z)).symm
    rw [show e (k (a z)) = z from (k.trans e).apply_symm_apply _] at h
    exact h
  refine ⟨ρ s,⟨eq,fun x => (gal s a b eq x).symm.trans (change a b (ρ s) (fun _ => rfl) x)⟩,?_⟩
  intro u hu
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  apply a.injective
  exact (hu.1 _).trans (eq _).symm
end Q473Plus
