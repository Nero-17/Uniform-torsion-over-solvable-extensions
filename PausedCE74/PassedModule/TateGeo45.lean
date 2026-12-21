import TateGeo26
import TateGeo20

namespace Q473Plus
open Q473.Main Q473.Fields Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L]
  (E : IntermediateField K (AlgebraicClosure K))

theorem restriction45_apply (s : Gal E) (x : AlgebraicClosure E) :
    (restriction26 E s).val (closure26 E x) = closure26 E (s.toAlgHom x) := by
  change closure26 E (s.toAlgHom ((closure26 E).symm (closure26 E x))) = _
  rw [AlgEquiv.symm_apply_apply]

variable (e : L ≃+* E)

noncomputable def residue45 : AlgebraicClosure L ≃+* AlgebraicClosure K :=
  (closure19 e).trans (closure26 E).toRingEquiv

theorem residue45_apply (s : Gal L) (x : AlgebraicClosure L) :
    (restriction26 E (gal20 e s)).val (residue45 E e x) =
      residue45 E e (s.toAlgHom x) := by
  change (restriction26 E (gal20 e s)).val (closure26 E (closure19 e x)) =
    closure26 E (closure19 e (s.toAlgHom x))
  rw [restriction45_apply, gal20_apply]

theorem residue45_points {X Y I : Type*}
    [MulAction (Gal L) X] [MulAction (Gal K) Y]
    (x : X → I → AlgebraicClosure L) (y : Y → I → AlgebraicClosure K)
    (separates : Function.Injective y)
    (hx : ∀ (s : Gal L) a i, x (s • a) i = s.toAlgHom (x a i))
    (hy : ∀ (s : Gal K) b i, y (s • b) i = s.toAlgHom (y b i))
    (f : X → Y) (hf : ∀ a i, y (f a) i = residue45 E e (x a i))
    (s : Gal L) (a : X) :
    f (s • a) = (show Gal K from (restriction26 E (gal20 e s)).val) • f a := by
  apply separates
  funext i
  rw [hf, hx, hy, hf]
  exact (residue45_apply E e s (x a i)).symm

end Q473Plus

