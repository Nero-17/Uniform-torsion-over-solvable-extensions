import TateGeo20
import Q473.Variety.Points

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety
namespace Q473Plus.Cad.LevelThree

variable {K E : Type} [Field K] [Field E] (e : K ≃+* E)

def base33 := Over.map (Spec.map (CommRingCat.ofHom e.toRingHom))

def point33 : (base33 e).obj (geometricSpec E) ⟶ geometricSpec K :=
  Over.homMk (Spec.map (CommRingCat.ofHom (closure19 e).toRingHom)) (by
    change Spec.map (CommRingCat.ofHom (closure19 e).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) =
      Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure E))) ≫
        Spec.map (CommRingCat.ofHom e.toRingHom)
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact closure19_commutes e)

theorem point33_square (σ : Field.absoluteGaloisGroup K) :
    (base33 e).map (specAction (gal20 e σ)) ≫ point33 e =
      point33 e ≫ specAction σ := by
  ext1
  change Spec.map (CommRingCat.ofHom (gal20 e σ).toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (closure19 e).toRingHom) =
    Spec.map (CommRingCat.ofHom (closure19 e).toRingHom) ≫
      Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact gal20_apply e σ

def sections33 (A : AbelianVariety K) :
    A.Points →+ A.sections ((base33 e).obj (geometricSpec E)) :=
  A.restrict (point33 e)

theorem sections33_equivariant (A : AbelianVariety K)
    (σ : Field.absoluteGaloisGroup K) (x : A.Points) :
    sections33 e A (σ • x) =
      A.restrict ((base33 e).map (specAction (gal20 e σ))) (sections33 e A x) := by
  unfold sections33
  rw [AbelianVariety.smul_def, ← A.restrict_comp, ← A.restrict_comp, point33_square]

end Q473Plus.Cad.LevelThree
