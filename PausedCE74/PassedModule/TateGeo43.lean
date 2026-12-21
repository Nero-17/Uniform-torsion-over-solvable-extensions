import TateGeo33
import Q473.DepthBridge.PullbackModel

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473Plus.Cad.LevelThree

variable {K E : Type} [Field K] [Field E] (e : K ≃+* E)

def iso43 : (base33 e).obj (geometricSpec E) ≅ geometricSpec K := by
  let u : (geometricSpec K).left ⟶ ((base33 e).obj (geometricSpec E)).left :=
    Spec.map (CommRingCat.ofHom (closure19 e).symm.toRingHom)
  have hu : u ≫ (point33 e).left = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (closure19 e).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (closure19 e).toRingHom) =
      𝟙 (Spec (.of (AlgebraicClosure K)))
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact (closure19 e).symm_apply_apply
  have hv : (point33 e).left ≫ u = 𝟙 _ := by
    change Spec.map (CommRingCat.ofHom (closure19 e).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (closure19 e).symm.toRingHom) =
      𝟙 (Spec (.of (AlgebraicClosure E)))
    rw [← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact (closure19 e).apply_symm_apply
  refine ⟨point33 e, Over.homMk u ?_, ?_, ?_⟩
  · have w := Over.w (point33 e)
    exact (congrArg (fun t => u ≫ t) w.symm).trans
      ((Category.assoc _ _ _).symm.trans (by rw [hu, Category.id_comp]))
  · ext1
    exact hv
  · ext1
    exact hu

def model43 (A : AbelianVariety K) :
    PullbackModel A (Spec.map (CommRingCat.ofHom e.toRingHom)) :=
  Classical.choice (exists_pullback_model A _)

def sectionEquiv43 (A : AbelianVariety K) :
    A.Points ≃+ A.sections ((base33 e).obj (geometricSpec E)) where
  toFun := A.restrict (iso43 e).hom
  invFun := A.restrict (iso43 e).inv
  left_inv x := by
    rw [← A.restrict_comp, Iso.inv_hom_id, A.restrict_id]
  right_inv x := by
    rw [← A.restrict_comp, Iso.hom_inv_id, A.restrict_id]
  map_add' := (A.restrict (iso43 e).hom).map_add

def points43 (A : AbelianVariety K) :
    A.Points ≃+ (model43 e A).variety.Points :=
  (sectionEquiv43 e A).trans ((model43 e A).eval (geometricSpec E)).symm

theorem points43_eval (A : AbelianVariety K) (x : A.Points) :
    (model43 e A).eval (geometricSpec E) (points43 e A x) = sections33 e A x :=
  ((model43 e A).eval (geometricSpec E)).apply_symm_apply (sectionEquiv43 e A x)

theorem points43_equivariant (A : AbelianVariety K)
    (σ : Field.absoluteGaloisGroup K) (x : A.Points) :
    points43 e A (σ • x) = gal20 e σ • points43 e A x := by
  apply ((model43 e A).eval (geometricSpec E)).injective
  rw [points43_eval, AbelianVariety.smul_def (model43 e A).variety (gal20 e σ),
    (model43 e A).natural, points43_eval]
  exact sections33_equivariant e A σ x

end Q473Plus.Cad.LevelThree
