import Legendre473CMComplex
import Legendre473CMTransfer
import Legendre473CMDimension

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.ModelBridge Q473.Division

namespace Q473Plus.Lie

variable {K : Type} [Field K] (A : AbelianVariety K) (ι : AlgebraicClosure K →+* ℂ)

abbrev legendre473_complexSpec : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom ι) ≫ (geometricSpec K).hom)

def legendre473_complexEnd : Prop :=
  ∃ e : ∀ T : Over (Spec (.of K)), (T ⟶ legendre473_complexSpec ι) →
      AddMonoid.End (A.sections T),
    (∀ {S T : Over (Spec (.of K))} (v : S ⟶ T) (p : T ⟶ legendre473_complexSpec ι)
      (x : A.sections T), e S (v ≫ p) (A.restrict v x) = A.restrict v (e T p x)) ∧
    ∀ m : ℤ, ∃ x : A.ComplexPoints ι, e _ (𝟙 _) x ≠ m • x

theorem legendre473_cm_base [CharZero K] (hd : A.dim = 1) (h : ¬ NoGeometricCMFactor A) :
    legendre473_complexEnd A ι := by
  unfold NoGeometricCMFactor at h
  push Not at h
  obtain ⟨B, hB, f, hrep, hf⟩ := h
  obtain ⟨F, hF⟩ := legendre473_cm_complex ι
    (legendre473_cm_transfer (poincareSplitting_of_dimension_one A hd) B hB f hrep hf)
  let q : legendre473_complexSpec ι ⟶ geometricSpec K :=
    Over.homMk (Spec.map (CommRingCat.ofHom ι)) rfl
  refine ⟨fun T p => F.app T (p ≫ q), ?_, ?_⟩
  · intro S T v p x
    exact (congrArg (fun u : S ⟶ geometricSpec K => F.app S u (A.restrict v x))
      (Category.assoc v p q)).trans (F.natural v (p ≫ q) x)
  · intro m
    obtain ⟨x, hx⟩ := hF m
    refine ⟨x, fun he => hx ?_⟩
    exact (congrArg (fun u : legendre473_complexSpec ι ⟶ geometricSpec K =>
      F.app (legendre473_complexSpec ι) u x) (Category.id_comp q)).symm.trans he

end Q473Plus.Lie
