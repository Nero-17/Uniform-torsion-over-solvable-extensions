import Q473Plus.ThreeFrame
import Q473Plus.MarkingTorsor
import Q473Plus.AbsoluteRegularFrame
import Q473Plus.Effect.KernelPointLayer
open Q473Plus.Effect.KernelPoint Q473.Main Q473.Fields Q473.Variety Q473.ModelBridge Q473.DepthBridge Matrix CategoryTheory
namespace Q473Plus
variable {K : Type} [Field K] [NumberField K] {m : ℕ} (A : AbelianVariety K)
local notation "V₃" => (Fin (2*m) → ZMod 3)
local notation "F₃" => Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3)
local notation "T₃" => sections A 3 1 (geometricSpec K)
set_option maxHeartbeats 1500000 in
theorem free_level_three (analytic : GeometricUniformisation) (dim : A.dim = m) :
    Nonempty (V₃ ≃+ T₃) ∧
    ∃ w : (V₃ ≃+ T₃) → F₃ → AlgebraicClosure K,
      (∀ a u, (∀ x, w a (x*u) = w a x) → u = 1) ∧
      (∀ a b (u : F₃), (∀ z, b z = a (u.val *ᵥ z)) → ∀ x, w b x = w a (x*u⁻¹)) ∧
      (∀ (s : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (a b : V₃ ≃+ T₃), (∀ z, b z =
         (specAction s ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from a z))) →
        ∀ x, w b x = s (w a x)) := by
  obtain ⟨ρ,ho,e,act⟩ := three_frame analytic A dim
  obtain ⟨v,hv,free⟩ := absolute_regular_frame_strong ρ ho
  let k := kernelAddEquiv A 3 1 (geometricSpec K)
  obtain ⟨w,f,h,hg⟩ := equivariant_free_markings ρ (k.trans e) v hv free
  refine ⟨⟨(k.trans e).symm⟩,w,f,h,?_⟩
  intro s a b eq
  refine hg s a b ?_
  intro z
  symm
  apply act s (k (a z)) (k (b z))
  rw [eq z]
  exact (kernel_galois A 3 1 s (a z)).symm
end Q473Plus
