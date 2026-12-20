import TateGeo61
namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473.ITateProd Q473.PrimeBridge
variable {K : Type} [Field K] {A B : AbelianVariety K} (P : BinaryProduct A B) (W : FinitePower P.variety 4) (n : ℕ) {C : Type*} [AddCommGroup C] (b : ↥(division A.Points n) →+ ↥(division B.Points n) →+ C)
noncomputable def geo72Pair (x y : division W.variety.Points n) : C := ∑ j : Fin 4, (b (geo61Division P W n x j).1 (geo61Division P W n y j).2 - b (geo61Division P W n y j).1 (geo61Division P W n x j).2)
theorem geo72Pair_apply (x y : division W.variety.Points n) : geo72Pair P W n b x y = ∑ j : Fin 4, (b (geo61Division P W n x j).1 (geo61Division P W n y j).2 - b (geo61Division P W n y j).1 (geo61Division P W n x j).2) := rfl
theorem geo72Pair_add_left (x y z : division W.variety.Points n) : geo72Pair P W n b (x+y) z = geo72Pair P W n b x z + geo72Pair P W n b y z := by
  unfold geo72Pair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_add, Pi.add_apply, Prod.fst_add, Prod.snd_add, AddMonoidHom.add_apply]
  abel
theorem geo72Pair_add_right (x y z : division W.variety.Points n) : geo72Pair P W n b x (y+z) = geo72Pair P W n b x y + geo72Pair P W n b x z := by
  unfold geo72Pair
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_add, Pi.add_apply, Prod.fst_add, Prod.snd_add, AddMonoidHom.add_apply]
  abel
theorem geo72Pair_self (x : division W.variety.Points n) : geo72Pair P W n b x x = 0 := by simp [geo72Pair]
end Q473Plus.Effect.RankTables
