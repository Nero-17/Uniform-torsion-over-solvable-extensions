import Q473Plus.Layers
import Q473.Variety.FieldStatements
import Q473Plus.Lie.EffectiveOutput

noncomputable section
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Fields Q473.Variety Q473.ModelBridge Q473.PrimeBridge

variable {g d : ℕ} (i : Member g d) (h : ℕ)

def towerLayerMap :
    ↥(i.variety.fieldTorsion (solvableLayer i.K h)) →+
      i.variety.fieldPoints (solvableClosure i.K) :=
  (i.variety.fieldTorsion (solvableClosure i.K)).subtype.comp
    ((i.variety.fieldTorsionEquiv (solvableClosure i.K)).symm.toAddMonoidHom.comp
      ((layers i.variety h).subtype.comp
        ((layerEquiv i.variety h).symm.toAddMonoidHom.comp
          (i.variety.fieldTorsionEquiv (solvableLayer i.K h)).toAddMonoidHom)))

theorem towerLayerMap_injective : Function.Injective (towerLayerMap i h) := by
  intro x y e
  apply (i.variety.fieldTorsionEquiv (solvableLayer i.K h)).injective
  apply (layerEquiv i.variety h).symm.injective
  apply Subtype.ext
  apply (i.variety.fieldTorsionEquiv (solvableClosure i.K)).symm.injective
  exact Subtype.ext e

theorem towerLayerMap_order_pos
    (x : ↥(i.variety.fieldTorsion (solvableLayer i.K h))) : 0 < addOrderOf x := by
  obtain ⟨n, hn, he⟩ := x.property
  exact Nat.pos_of_dvd_of_pos
    (addOrderOf_dvd_of_nsmul_eq_zero (show n • x = 0 from Subtype.ext he)) hn

end Q473Plus.Effect.RankTables
