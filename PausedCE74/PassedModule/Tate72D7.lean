import Tate70C7

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables
open Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] {A B : AbelianVariety K}
  (P : BinaryProduct A B) (W : FinitePower P.variety 4) (p n : ℕ)
  (b : ↥(division A.Points (p^(n+1))) →+
    ↥(division B.Points (p^(n+1))) →+ Additive (rootsOfUnity (p^(n+1)) L))

theorem uniqueEval72D7 (x y : ↥(division W.variety.Points (p^n)))
    (hx : x ∈ Set.range (down76 (M := W.variety.Points) p n))
    (hy : y ∈ Set.range (down76 (M := W.variety.Points) p n)) :
    ∃! z : Additive (rootsOfUnity (p^n) L), ∀ a c,
      down76 p n a = x → down76 p n c = y →
      rootDown91 p n (geo72Pair P W (p^(n+1)) b a c) = z := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨c, rfl⟩ := hy
  refine ⟨rootDown91 p n (geo72Pair P W (p^(n+1)) b a c), ?_, ?_⟩
  · intro a' c' ha hc
    exact liftIndependent70C7 P W p n b a' a c' c ha hc
  · intro z hz
    exact (hz a c rfl rfl).symm

theorem uniquePair72D7 (surj : Function.Surjective (down76 (M := W.variety.Points) p n)) :
    ∃! q : ↥(division W.variety.Points (p^n)) → ↥(division W.variety.Points (p^n)) →
        Additive (rootsOfUnity (p^n) L), ∀ a c,
      q (down76 p n a) (down76 p n c) =
        rootDown91 p n (geo72Pair P W (p^(n+1)) b a c) := by
  have h := fun x y => uniqueEval72D7 P W p n b x y (surj x) (surj y)
  refine ⟨fun x y => Classical.choose (h x y).exists, ?_, ?_⟩
  · intro a c
    exact (Classical.choose_spec (h (down76 p n a) (down76 p n c)).exists a c rfl rfl).symm
  · intro q hq
    funext x y
    obtain ⟨a, rfl⟩ := surj x
    obtain ⟨c, rfl⟩ := surj y
    exact (hq a c).trans
      (Classical.choose_spec (h (down76 p n a) (down76 p n c)).exists a c rfl rfl)

def map72D7 {M : Type} [AddCommGroup M] (f : M →+ M) (m : ℕ)
    (x : ↥(division M m)) : ↥(division M m) :=
  ⟨f x.val, by
    change m • f x.val = 0
    rw [← map_nsmul, show m • x.val = 0 from x.property, map_zero]⟩

theorem preserve72D7 (f : W.variety.Points →+ W.variety.Points)
    (pres : ∀ a c, geo72Pair P W (p^(n+1)) b (map72D7 f (p^(n+1)) a)
      (map72D7 f (p^(n+1)) c) = geo72Pair P W (p^(n+1)) b a c)
    (q : ↥(division W.variety.Points (p^n)) → ↥(division W.variety.Points (p^n)) →
      Additive (rootsOfUnity (p^n) L))
    (hq : ∀ a c, q (down76 p n a) (down76 p n c) =
      rootDown91 p n (geo72Pair P W (p^(n+1)) b a c))
    (a c : ↥(division W.variety.Points (p^(n+1)))) :
    q (map72D7 f (p^n) (down76 p n a)) (map72D7 f (p^n) (down76 p n c)) =
      q (down76 p n a) (down76 p n c) := by
  have commute (x : ↥(division W.variety.Points (p^(n+1)))) :
      map72D7 f (p^n) (down76 p n x) = down76 p n (map72D7 f (p^(n+1)) x) :=
    Subtype.ext (map_nsmul f p x.val)
  rw [commute a, commute c, hq, hq, pres]

end Q473Plus
