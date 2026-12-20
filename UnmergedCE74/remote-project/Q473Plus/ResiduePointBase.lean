import Q473Plus.BaseChange
import Q473.DepthBridge.ChangeEnds

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473Plus
open Q473.Variety Q473.DepthBridge

variable (E K : Type) [Field E] [Field K] [NumberField E] [NumberField K] [Algebra E K]

def residueSpecMap : Spec (.of K) ⟶ Spec (.of E) :=
  Spec.map (CommRingCat.ofHom (algebraMap E K))

def residueClosureIso : geometricSpec E ≅ (Over.map (residueSpecMap E K)).obj (geometricSpec K) := by
  let e := (residueEmbeddingPair E K).val.2
  let r := e.toCommRingCatIso
  let i : Spec (.of (AlgebraicClosure E)) ≅ Spec (.of (AlgebraicClosure K)) :=
    { hom := Spec.map r.hom
      inv := Spec.map r.inv
      hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id] }
  refine Over.isoMk i ?_
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫
    Spec.map (CommRingCat.ofHom (algebraMap E K)) =
    Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure E)))
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro z
  exact ((residueEmbeddingPair E K).property (algebraMap E K z)).trans
    ((residueEmbeddingPair E K).val.1.commutes z)

variable {E K} {A : AbelianVariety E} (B : PullbackModel A (residueSpecMap E K))

def residuePointEquiv : B.variety.Points ≃+ A.Points :=
  B.geometricPoints (residueClosureIso E K)

theorem residuePointEquiv_smul (s : Field.absoluteGaloisGroup K) (x : B.variety.Points) :
    residuePointEquiv B (s • x) =
      (show Field.absoluteGaloisGroup E from residueRestriction E K s) • residuePointEquiv B x := by
  let e := (residueEmbeddingPair E K).val.2
  let σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := s
  let τ := residueRestriction E K σ
  have he : (residueClosureIso E K).hom ≫ (Over.map (residueSpecMap E K)).map (specAction s) =
      specAction (show Field.absoluteGaloisGroup E from τ) ≫ (residueClosureIso E K).hom := by
    ext1
    change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) =
      Spec.map (CommRingCat.ofHom τ.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro z
    change e (σ z) = e (σ (e.symm (e z)))
    rw [e.symm_apply_apply]
  change A.restrict (residueClosureIso E K).hom
    (B.eval _ (B.variety.restrict (specAction s) x)) =
      A.restrict (specAction (show Field.absoluteGaloisGroup E from τ))
        (A.restrict (residueClosureIso E K).hom (B.eval _ x))
  erw [B.natural, ← A.restrict_comp, ← A.restrict_comp, he]


end Q473Plus

