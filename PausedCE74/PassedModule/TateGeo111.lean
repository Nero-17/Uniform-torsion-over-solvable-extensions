import TateGeo103

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473.PrimeBridge
open Q473Plus.Cad.LevelThree

variable {K L : Type} [Field K] [Field L] {A B : AbelianVariety K}
  (P : BinaryProduct A B) (W : FinitePower P.variety 4) (n : ℕ) [NeZero n]
  (b : ↥(division A.Points n) →+ ↥(division B.Points n) →+ Additive (rootsOfUnity n L))
  {r : ℕ}

/-- The finite-level graph in coordinates of the dual marking. -/
theorem geo111_graph
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    (e : (Fin r → ZMod n) ≃+ ↥(division W.variety.Points n))
    (u : AddAut ↥(division W.variety.Points n))
    (x y : division W.variety.Points n) :
    y = u x ↔ ∀ j : Fin r,
      geo89Incl L n (geo82Dual P W n b y (e (Pi.single j 1))) =
      geo89Incl L n (geo82Dual P W n b (u x) (e (Pi.single j 1))) := by
  constructor
  · rintro rfl j
    rfl
  · exact geo103_separate P W n b left right e y (u x)

/-- An arbitrary change of marking tests the same graph. -/
theorem geo111_change
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    (e : (Fin r → ZMod n) ≃+ ↥(division W.variety.Points n))
    (c : AddAut (Fin r → ZMod n))
    (u : AddAut ↥(division W.variety.Points n))
    (x y : division W.variety.Points n) :
    (∀ j : Fin r, geo89Incl L n (geo82Dual P W n b y (e (c (Pi.single j 1)))) =
      geo89Incl L n (geo82Dual P W n b (u x) (e (c (Pi.single j 1))))) ↔
    (∀ j : Fin r, geo89Incl L n (geo82Dual P W n b y (e (Pi.single j 1))) =
      geo89Incl L n (geo82Dual P W n b (u x) (e (Pi.single j 1)))) :=
  (geo111_graph P W n b left right (c.trans e) u x y).symm.trans
    (geo111_graph P W n b left right e u x y)

end Q473Plus.Effect.RankTables
