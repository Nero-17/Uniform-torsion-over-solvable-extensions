import Tate72D3

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473.PrimeBridge

theorem hom76E2 {K : Type} [Field K] [NumberField K] {A B : AbelianVariety K}
    (P : BinaryProduct A B) (W : FinitePower P.variety 4)
    (b : ↥(division A.Points 3) →+ ↥(division B.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure K)))
    (onto : ∀ φ : ↥(division A.Points 3) →+ Additive (rootsOfUnity 3 (AlgebraicClosure K)),
      ∃ d, ∀ a, b a d = φ a)
    {r s : ℕ} (eA : (Fin r → ZMod 3) ≃+ ↥(division A.Points 3))
    (eB : (Fin r → ZMod 3) ≃+ ↥(division B.Points 3))
    (l : Additive (rootsOfUnity 3 (AlgebraicClosure K)) ≃+ ZMod 3)
    (e : (Fin s → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    (f g : ↥(division W.variety.Points 3) →+ ↥(division W.variety.Points 3))
    (h : ∀ i j : Fin s, geo72Pair P W 3 b (f (e (Pi.single i 1))) (e (Pi.single j 1)) =
      geo72Pair P W 3 b (g (e (Pi.single i 1))) (e (Pi.single j 1))) : f = g := by
  refine hom72D3 P W b eA eB l ?_ e f g h
  intro a ha
  let frame := e.trans (geo61Division P W 3)
  let diag : ↥(division A.Points 3) →+ (Fin 4 → ↥(division A.Points 3) × ↥(division B.Points 3)) :=
    { toFun := fun z _ => (z, 0)
      map_zero' := rfl
      map_add' := by intro v w; funext i; simp }
  have hz : frame.symm (diag a) = 0 := by
    funext j
    let φ : ↥(division A.Points 3) →+ Additive (rootsOfUnity 3 (AlgebraicClosure K)) :=
      { toFun := fun z => l.symm (frame.symm (diag z) j)
        map_zero' := by simp
        map_add' := by intro v w; simp }
    obtain ⟨d, hd⟩ := onto φ
    apply l.symm.injective
    change φ a = l.symm 0
    rw [map_zero, ← hd]
    exact ha d
  have he : diag a = 0 := frame.symm.injective (hz.trans (map_zero frame.symm).symm)
  exact congrArg Prod.fst (congrFun he (0 : Fin 4))

end Q473Plus.Effect.RankTables

