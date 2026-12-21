import Q473HilbertResiduePoint
import Q473HilbertUniversalGlueBase

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload

theorem hilbert_residue_overlap1113 {g d : ℕ} (i : Member g d)
    {A : Type} [CommRing A] [Algebra ℚ A] (v : A →ₐ[ℚ] i.K)
    {K : Type} [Field K] {X Y : Scheme.{0}} {q : Y ⟶ Spec (.of K)}
    (H : FineHilbertRepresentation q) (p : X ⟶ Spec (.of K))
    (U : X.OpenCover.{0}) (families : ∀ j, H.Family (U.f j ≫ p))
    (f : X ⟶ Y) (hf : ∀ j, U.f j ≫ f = H.maps U p families j)
    (j k : U.I₀) (a : Spec (.of A) ⟶ U.X j) (b : Spec (.of A) ⟶ U.X k)
    (overlap : a ≫ U.f j = b ≫ U.f k) :
    Module.finrank ℚ (evaluationResidue1113 v) ≤ d ∧
    Spec.map (CommRingCat.ofHom v.toRingHom) ≫ a ≫ H.maps U p families j =
      Spec.map (CommRingCat.ofHom (evaluationResidue1113 v).val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (evaluationToResidue1113 v).toRingHom) ≫
        b ≫ H.maps U p families k := by
  obtain ⟨degree, _, fact, _⟩ := hilbert_residue_point1113 i v
    (b ≫ H.maps U p families k) (J := Unit) (fun _ _ => 0) (fun _ _ => 0)
  refine ⟨degree, ?_⟩
  rw [← fact, ← hf j, ← hf k, ← Category.assoc a, overlap, Category.assoc b]

end Q473Plus.Cad
