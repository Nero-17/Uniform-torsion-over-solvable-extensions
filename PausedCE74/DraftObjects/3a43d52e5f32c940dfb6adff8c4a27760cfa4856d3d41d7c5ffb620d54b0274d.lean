import Main02Next
import IImageTransfer

namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473.ITateProd

variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
  (p : ℕ) [Fact p.Prime] (n : ℕ)

theorem primaryBasisLevel473 (analytic : GeometricUniformisation) :
    Finite ↥(division A.Points (p ^ n)) ∧
    ∃ coord : geometricTate A p → ↥(division A.Points (p ^ n)),
      Function.Surjective coord ∧ (∀ x, (coord x).val = (x.val n).val) ∧
      ∀ x y, coord x = coord y ↔
        ∃ z : geometricTate A p, (p ^ n : ℕ) • z = x - y := by
  classical
  obtain ⟨ι, u, _⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 A
  let e := (A.divisionEquiv ι u (p ^ n) (pow_pos (Fact.out : p.Prime).pos n)).toEquiv
  let q := geometricQuot473 A p n analytic
  refine ⟨Finite.of_injective e e.injective,
    fun x => q (QuotientAddGroup.mk x), ?_, fun _ => rfl, ?_⟩
  · intro t
    obtain ⟨v, rfl⟩ := q.surjective t
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective v
    exact ⟨x, rfl⟩
  · intro x y
    rw [q.injective.eq_iff, QuotientAddGroup.eq_iff_sub_mem]
    exact level_kernel _ n

end Q473Plus.Effect.RankTables
