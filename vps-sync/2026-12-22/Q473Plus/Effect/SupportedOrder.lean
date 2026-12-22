import Q473Plus.Primary
import Q473Plus.Lie.EffectiveOutput

open Q473.ModelBridge Q473.PrimeBridge Q473.Main Q473.Fields Q473.Variety

namespace Q473Plus.Effect.RankTables
open Q473.DepthBridge Q473Plus.Lie Q473.Division Q473.GroupTheory Q473.Rank

theorem supported_to_order {g d B : ℕ} (ps : Supported g d B) :
    ∀ i : Member g d, ∀ x : i.variety.fieldPoints (solvableClosure i.K),
      0 < addOrderOf x → ∀ p : ℕ, p.Prime → p ∣ addOrderOf x → p ≤ B := by
  intro i x hx p hp hd
  by_contra! h
  obtain ⟨y, hy, ne⟩ := primeWitness hp hd hx
  apply ne
  apply i.variety.toGeometric_injective (solvableClosure i.K)
  rw [map_zero]
  by_contra nz
  have mem := (i.variety.toGeometric_mem_torsionOver_iff _ y).mpr ⟨p, hp.pos, hy⟩
  obtain ⟨k, fix⟩ := solvable_fixes_point i.variety _ (i.variety.point_stabilizer_isOpen _) mem
  exact (not_le.mpr h) (ps i p hp _ nz (by rw [← map_nsmul, hy, map_zero]) k fix)

end Q473Plus.Effect.RankTables

