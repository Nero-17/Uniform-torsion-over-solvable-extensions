import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Restrict

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
namespace Q473.CE74.UnitSquare
noncomputable section
universe u
variable {X B : Scheme.{u}} (i : B ⟶ X) (U : X.Opens)

def direct :
    pushforward (i ⁻¹ᵁ U).ι ⋙ pushforward i ≅
    pushforward (i ∣_ U) ⋙ pushforward U.ι :=
  pushforwardComp _ _ ≪≫
    eqToIso (congrArg (fun f => pushforward f) (morphismRestrict_ι i U).symm) ≪≫
    (pushforwardComp _ _).symm

def upstairs := ((pullbackPushforwardAdjunction i).comp
  (restrictAdjunction (i ⁻¹ᵁ U).ι)).ofNatIsoRight (direct i U)

def downstairs := (restrictAdjunction U.ι).comp (pullbackPushforwardAdjunction (i ∣_ U))

def comparison := (upstairs i U).leftAdjointUniq (downstairs i U)

theorem unit_square (M : X.Modules) :
    (upstairs i U).unit.app M ≫
      (pushforward U.ι).map ((pushforward (i ∣_ U)).map ((comparison i U).hom.app M)) =
    (downstairs i U).unit.app M := by
  exact (upstairs i U).unit_leftAdjointUniq_hom_app (downstairs i U) M

theorem restricted_unit (M : X.Modules) :
    ((restrictAdjunction U.ι).homEquiv M ((pushforward (i ∣_ U)).obj ((restrictFunctor (i ⁻¹ᵁ U).ι).obj ((pullback i).obj M)))).symm ((upstairs i U).unit.app M) ≫
      (pushforward (i ∣_ U)).map ((comparison i U).hom.app M) =
    (pullbackPushforwardAdjunction (i ∣_ U)).unit.app ((restrictFunctor U.ι).obj M) := by
  apply ((restrictAdjunction U.ι).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
  exact unit_square i U M

end
end Q473.CE74.UnitSquare
#print axioms Q473.CE74.UnitSquare.restricted_unit
