import A2

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Q473.ITateProd Q473.DepthBridge Q473Plus.Effect.RankTables
open Q473Plus.Cad.LevelThree

variable {K L F : Type} [Field K] [Field L] [Field F]
  [NumberField K] [NumberField L] [Algebra K L]
  {A B : AbelianVariety K} (P : BinaryProduct A B) (W : FinitePower P.variety 4)
  (U : PullbackModel W.variety (residueSpecMap K L)) (n : ℕ) [NeZero n]
  (dual : ↥(division B.Points n) ≃+
    (↥(division A.Points n) →+ Additive (rootsOfUnity n F)))
  {s r : ℕ}

noncomputable def dualPair66B2 :
    ↥(division A.Points n) →+ ↥(division B.Points n) →+ Additive (rootsOfUnity n F) where
  toFun a :=
    { toFun := fun d => dual d a
      map_zero' := by rw [map_zero]; rfl
      map_add' := by intro d t; rw [map_add]; rfl }
  map_zero' := by
    apply AddMonoidHom.ext
    intro d
    exact map_zero (dual d)
  map_add' := by
    intro a z
    apply AddMonoidHom.ext
    intro d
    exact map_add (dual d) a z

theorem dualFrame66B2
    (coord : ↥(division A.Points n) ≃+ (Fin s → ZMod n))
    (χ : ZMod n ≃+ Additive (rootsOfUnity n F))
    (e : (Fin r → ZMod n) ≃+ ↥(division U.variety.Points n))
    (x y : division U.variety.Points n)
    (h : ∀ j : Fin r,
      geo72Pair P W n (dualPair66B2 n dual) (residueLevel138 U n x)
        (residueLevel138 U n (e (Pi.single j 1))) =
      geo72Pair P W n (dualPair66B2 n dual) (residueLevel138 U n y)
        (residueLevel138 U n (e (Pi.single j 1)))) : x = y := by
  apply residueDualFrame65A2 P W U n (dualPair66B2 n dual) dual
    (fun _ _ => rfl) coord χ.toAddMonoidHom χ.injective e x y
  intro j
  exact congrArg (geo89Incl F n) (h j)

end Q473Plus
