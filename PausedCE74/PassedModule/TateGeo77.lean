import TateGeo55

noncomputable section
namespace Q473Plus
open Q473.Main CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge Q473.Fields
variable {K : Type} [Field K] (E : IntermediateField K (AlgebraicClosure K))

def base77 : Spec (.of E) ⟶ Spec (.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K E))

def comparison77 : geometricSpec K ⟶ (Over.map (base77 E)).obj (geometricSpec E) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (closure26 E).toAlgHom.toRingHom)) (by
    change Spec.map (CommRingCat.ofHom (closure26 E).toAlgHom.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure E))) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K E))) =
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact ((closure26 E).commutes (algebraMap K E x)).trans
      (IsScalarTower.algebraMap_apply K E (AlgebraicClosure K) x).symm)

theorem square77 (s : Gal E) :
    comparison77 E ≫ (Over.map (base77 E)).map (specAction s) =
      specAction (restriction26 E s).val ≫ comparison77 E := by
  ext1
  change Spec.map (CommRingCat.ofHom (closure26 E).toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom s.toAlgHom.toRingHom) =
    Spec.map (CommRingCat.ofHom (restriction26 E s).val.toAlgHom.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (closure26 E).toAlgHom.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (restriction45_apply E s x).symm

variable (A : AbelianVariety K) (P : PullbackModel A (base77 E))

def points77 : P.variety.Points →+ A.Points :=
  (A.restrict (comparison77 E)).comp (P.eval (geometricSpec E)).toAddMonoidHom

theorem points77_action (s : Gal E) (x : P.variety.Points) :
    points77 E A P (s • x) = (show Gal K from (restriction26 E s).val) • points77 E A P x := by
  change A.restrict (comparison77 E)
    (P.eval (geometricSpec E) (P.variety.restrict (specAction s) x)) =
    A.restrict (specAction (restriction26 E s).val)
      (A.restrict (comparison77 E) (P.eval (geometricSpec E) x))
  rw [P.natural, ← A.restrict_comp, ← A.restrict_comp, square77]

end Q473Plus

