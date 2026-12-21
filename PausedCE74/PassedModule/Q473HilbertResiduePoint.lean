import CadEvaluationResidue1113
import Q473HilbertSampleClassifiedPoints

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open CategoryTheory AlgebraicGeometry

theorem hilbert_residue_point1113 {g d : ℕ} (i : Member g d)
    {A : Type} [CommRing A] [Algebra ℚ A] (v : A →ₐ[ℚ] i.K)
    {Y : Scheme.{0}} (chart : Spec (.of A) ⟶ Y)
    {J : Type} (pair standard : J → J → A) :
    Module.finrank ℚ (evaluationResidue1113 v) ≤ d ∧
    Module.finrank (evaluationResidue1113 v) i.K ≤ d ∧
    Spec.map (CommRingCat.ofHom v.toRingHom) ≫ chart =
      Spec.map (CommRingCat.ofHom (evaluationResidue1113 v).val.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (evaluationToResidue1113 v).toRingHom) ≫ chart ∧
    ((∀ j k, v (pair j k) = v (standard j k)) ↔
      ∀ j k, evaluationToResidue1113 v (pair j k) =
        evaluationToResidue1113 v (standard j k)) := by
  obtain ⟨_, _, _, h, h'⟩ := evaluation_member_degree1113 i v
  refine ⟨h, h', ?_, ?_⟩
  · rw [← Category.assoc, ← Spec.map_comp]
    rfl
  · exact ⟨fun e j k => Subtype.ext (e j k), fun e j k =>
      congrArg (fun a : evaluationResidue1113 v => (a : i.K)) (e j k)⟩

end Q473Plus.Cad
