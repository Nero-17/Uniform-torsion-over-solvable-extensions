import Tate76E3

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473.PrimeBridge

theorem left80F2 {K : Type} [Field K] {A B : AbelianVariety K}
    (P : BinaryProduct A B) (W : FinitePower P.variety 4)
    (b : ↥(division A.Points 3) →+ ↥(division B.Points 3) →+
      Additive (rootsOfUnity 3 (AlgebraicClosure K)))
    (onto : ∀ φ : ↥(division A.Points 3) →+ Additive (rootsOfUnity 3 (AlgebraicClosure K)),
      ∃ d, ∀ a, b a d = φ a)
    {s : ℕ}

    (l : Additive (rootsOfUnity 3 (AlgebraicClosure K)) ≃+ ZMod 3)
    (e : (Fin s → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    : ∀ a, (∀ d, b a d = 0) → a = 0 := by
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

open Q473Plus.Cad.LevelThree
variable {K : Type} [Field K] {A B : AbelianVariety K}
variable (P : BinaryProduct A B) (W : FinitePower P.variety 4)
  (b : ↥(division A.Points 3) →+ ↥(division B.Points 3) →+
    Additive (rootsOfUnity 3 (AlgebraicClosure K)))
  {r s : ℕ}
  (eA : (Fin r → ZMod 3) ≃+ ↥(division A.Points 3))
  (eB : (Fin r → ZMod 3) ≃+ ↥(division B.Points 3))
  (l : Additive (rootsOfUnity 3 (AlgebraicClosure K)) ≃+ ZMod 3)
  (onto : ∀ φ : ↥(division A.Points 3) →+ Additive (rootsOfUnity 3 (AlgebraicClosure K)),
    ∃ d, ∀ a, b a d = φ a)
  (e : (Fin s → ZMod 3) ≃+ ↥(division W.variety.Points 3))

include eA eB l onto in
theorem matrix80F2 (σ τ : Field.absoluteGaloisGroup K) :
    (∀ x : division W.variety.Points 3, σ • x.val = τ • x.val) ↔
    ∀ i j : Fin s,
      geo89Incl (AlgebraicClosure K) 3 (geo72Pair P W 3 b
        (restrict76E3 W.variety σ (e (Pi.single i 1))) (e (Pi.single j 1))) =
      geo89Incl (AlgebraicClosure K) 3 (geo72Pair P W 3 b
        (restrict76E3 W.variety τ (e (Pi.single i 1))) (e (Pi.single j 1))) := by
  exact matrix76E3 P W b eA eB l (left80F2 P W b onto l e) e σ τ

end Q473Plus.Effect.RankTables

