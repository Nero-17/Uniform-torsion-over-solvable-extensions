import TateGeo45
import Q473.DepthBridge.PullbackModel
import ITateProd

namespace Q473Plus
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge Q473.ITateProd
open Q473.Fields Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] (A : AbelianVariety K)
  (f : Spec (.of L) ⟶ Spec (.of K)) (P : PullbackModel A f)
  (T : Over (Spec (.of L)))

theorem pullback55 (v : T ⟶ T) (x : P.variety.sections T) :
    P.eval T (P.variety.restrict v x) =
      A.restrict ((Over.map f).map v) (P.eval T x) :=
  P.natural v x

theorem pullback55_tower (p : ℕ) (v : T ⟶ T)
    (x : tower ℤ p (P.variety.sections T)) :
    onTower ℤ p (P.eval T).toAddMonoidHom
      (onTower ℤ p (P.variety.restrict v) x) =
    onTower ℤ p (A.restrict ((Over.map f).map v))
      (onTower ℤ p (P.eval T).toAddMonoidHom x) := by
  apply Subtype.ext
  funext n
  exact P.natural v (x.val n)

theorem restriction55 (E : IntermediateField K (AlgebraicClosure K))
    (e : L ≃+* E) (s : Field.absoluteGaloisGroup L) :
    (residue45 E e).trans (restriction26 E (gal20 e s)).val.toRingEquiv =
      s.toRingEquiv.trans (residue45 E e) := by
  apply RingEquiv.ext
  exact residue45_apply E e s

end Q473Plus

