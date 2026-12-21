import TateGeo103
import TateGeo138

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables
open Q473Plus.Cad.LevelThree

variable {K L F : Type} [Field K] [Field L] [Field F]
  [NumberField K] [NumberField L] [Algebra K L]
  {A B : AbelianVariety K} (P : BinaryProduct A B) (W : FinitePower P.variety 4)
  (U : PullbackModel W.variety (residueSpecMap K L)) (n : ℕ) [NeZero n]
  (b : ↥(division A.Points n) →+ ↥(division B.Points n) →+ Additive (rootsOfUnity n F))
  {s r : ℕ}

theorem residueDualFrame65A2
    (dual : ↥(division B.Points n) ≃+
      (↥(division A.Points n) →+ Additive (rootsOfUnity n F)))
    (eval : ∀ a d, b a d = dual d a)
    (coord : ↥(division A.Points n) ≃+ (Fin s → ZMod n))
    (χ : ZMod n →+ Additive (rootsOfUnity n F)) (hi : Function.Injective χ)
    (e : (Fin r → ZMod n) ≃+ ↥(division U.variety.Points n))
    (x y : division U.variety.Points n)
    (h : ∀ j : Fin r,
      geo89Incl F n (geo72Pair P W n b (residueLevel138 U n x)
        (residueLevel138 U n (e (Pi.single j 1)))) =
      geo89Incl F n (geo72Pair P W n b (residueLevel138 U n y)
        (residueLevel138 U n (e (Pi.single j 1))))) : x = y := by
  have left : ∀ a, (∀ d, b a d = 0) → a = 0 := by
    intro a ha
    apply coord.injective
    rw [map_zero]
    funext j
    change coord a j = 0
    apply hi
    rw [map_zero]
    let f : ↥(division A.Points n) →+ Additive (rootsOfUnity n F) :=
      { toFun := fun z => χ (coord z j)
        map_zero' := by simp
        map_add' := by intros; simp }
    obtain ⟨d, hd⟩ := dual.surjective f
    change f a = 0
    rw [← hd, ← eval]
    exact ha d
  have right : ∀ d, (∀ a, b a d = 0) → d = 0 := by
    intro d hd
    apply dual.injective
    rw [map_zero]
    apply AddMonoidHom.ext
    intro a
    exact (eval a d).symm.trans (hd a)
  apply (residueLevel138 U n).injective
  exact geo103_separate P W n b left right (e.trans (residueLevel138 U n))
    (residueLevel138 U n x) (residueLevel138 U n y) h

end Q473Plus
