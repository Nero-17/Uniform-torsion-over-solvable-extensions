import TowerGreenbergCatalog
import TowerDepthSource

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.Variety Q473.PrimeBridge
open Q473.Fields

theorem member_layer_exact_order {g d : ℕ} (i : Member g d) (h : ℕ)
    (x : ↥(i.variety.fieldTorsion (solvableLayer i.K h))) :
    addOrderOf x ≠ 0 ∧ addOrderOf x = addOrderOf x.val := by
  have eq : addOrderOf x = addOrderOf x.val :=
    (addOrderOf_injective (i.variety.fieldTorsion (solvableLayer i.K h)).subtype
      (fun _ _ e => Subtype.ext e) x).symm
  have mem : ∃ n : ℕ, 0 < n ∧ n • x.val = 0 := x.property
  obtain ⟨n, hn, hx⟩ := mem
  have annihilate : n • x = 0 := Subtype.ext hx
  exact ⟨(Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero annihilate) hn).ne', eq⟩

end Q473Plus.Effect.RankTables
