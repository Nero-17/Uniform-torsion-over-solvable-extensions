import Tate52A3
import TateGeo103

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
open Q473Plus.Cad.LevelThree

variable {K : Type} [Field K] {A B X : AbelianVariety K}
  (b : ↥(division A.Points 3) →+ ↥(division B.Points 3) →+
    Additive (rootsOfUnity 3 (AlgebraicClosure K)))

noncomputable def rightCharacter65 (d : division B.Points 3) :
    ↥(division A.Points 3) →+ Additive (rootsOfUnity 3 (AlgebraicClosure K)) where
  toFun x := b x d
  map_zero' := by rw [map_zero]; rfl
  map_add' x y := by rw [map_add]; rfl

theorem rightCharacter65_pullback {p : ℕ} (hp : Nat.Coprime p 3)
    (f : ↥(division A.Points 3) →+ ↥(division X.Points 3))
    (g : ↥(division X.Points 3) →+ ↥(division A.Points 3))
    (gf : ∀ x, g (f x) = p • x) (d : division B.Points 3) :
    (rightCharacter65 b d).comp g = 0 ↔ rightCharacter65 b d = 0 := by
  constructor
  · intro h
    apply dual_cancel52A3 hp f g gf
    intro x
    exact DFunLike.congr_fun h (f x)
  · intro h
    rw [h]
    rfl

theorem rightCharacter65_fixed (P : BinaryProduct A B) (W : FinitePower P.variety 4)
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (inj : Function.Injective (rightCharacter65 b)) {r : ℕ}
    (e : (Fin r → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    (σ : AddAut ↥(division W.variety.Points 3)) (x : division W.variety.Points 3) :
    σ x = x ↔ ∀ j : Fin r,
      geo89Incl (AlgebraicClosure K) 3 (geo72Pair P W 3 b (σ x) (e (Pi.single j 1))) =
      geo89Incl (AlgebraicClosure K) 3 (geo72Pair P W 3 b x (e (Pi.single j 1))) := by
  refine geo103_fixed_iff P W 3 b left ?_ e σ x
  intro d hd
  apply inj
  apply AddMonoidHom.ext
  intro a
  change b a d = b a 0
  rw [hd a, map_zero]

end Q473Plus.Effect.RankTables
