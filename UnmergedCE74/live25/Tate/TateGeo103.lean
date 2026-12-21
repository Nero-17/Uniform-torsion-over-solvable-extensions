import TateGeo82
import TateGeo91

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473.PrimeBridge
open Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] {A B : AbelianVariety K}
  (P : BinaryProduct A B) (W : FinitePower P.variety 4) (n : ℕ) [NeZero n]
  (b : ↥(division A.Points n) →+ ↥(division B.Points n) →+ Additive (rootsOfUnity n L))
  {r : ℕ}

theorem geo103_separate
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    (e : (Fin r → ZMod n) ≃+ ↥(division W.variety.Points n))
    (x y : division W.variety.Points n)
    (h : ∀ j : Fin r, geo89Incl L n (geo72Pair P W n b x (e (Pi.single j 1))) =
      geo89Incl L n (geo72Pair P W n b y (e (Pi.single j 1)))) : x = y := by
  apply e.symm.injective
  apply sub_eq_zero.mp
  apply geo82_standard P W n b left right e
  intro j
  rw [map_sub, e.apply_symm_apply, e.apply_symm_apply]
  change geo82Dual P W n b (x - y) (e (Pi.single j 1)) = 0
  rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero]
  exact geo89Incl_injective (L := L) n (h j)

theorem geo103_fixed_iff
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    (e : (Fin r → ZMod n) ≃+ ↥(division W.variety.Points n))
    (σ : AddAut ↥(division W.variety.Points n)) (x : division W.variety.Points n) :
    σ x = x ↔ ∀ j : Fin r,
      geo89Incl L n (geo72Pair P W n b (σ x) (e (Pi.single j 1))) =
      geo89Incl L n (geo72Pair P W n b x (e (Pi.single j 1))) := by
  exact ⟨fun h j => by rw [h], geo103_separate P W n b left right e (σ x) x⟩

end Q473Plus.Effect.RankTables
