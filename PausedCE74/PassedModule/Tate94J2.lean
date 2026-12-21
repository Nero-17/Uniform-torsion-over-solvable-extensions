import B2
import Tate90H2

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
open Q473Plus.Cad.LevelThree

variable {K : Type} [Field K] [NumberField K] {A B : AbelianVariety K}
  (P : BinaryProduct A B) (W : FinitePower P.variety 4)
  (dual : ↥(division B.Points 3) ≃+
    (↥(division A.Points 3) →+ Additive (rootsOfUnity 3 (AlgebraicClosure K))))
  {r s : ℕ}
  (eA : (Fin r → ZMod 3) ≃+ ↥(division A.Points 3))
  (eB : (Fin r → ZMod 3) ≃+ ↥(division B.Points 3))
  (l : Additive (rootsOfUnity 3 (AlgebraicClosure K)) ≃+ ZMod 3)
  (e : (Fin s → ZMod 3) ≃+ ↥(division W.variety.Points 3))

theorem right94J2 (d t : division B.Points 3)
    (h : ∀ a, dualPair66B2 3 dual a d = dualPair66B2 3 dual a t) : d = t :=
  dual.injective (AddMonoidHom.ext fun a => h a)

include l e in
theorem left94J2 (a : division A.Points 3)
    (h : ∀ d, dualPair66B2 3 dual a d = 0) : a = 0 := by
  refine left80F2 P W (dualPair66B2 3 dual) ?_ l e a h
  intro φ
  obtain ⟨d, hd⟩ := dual.surjective φ
  exact ⟨d, fun z => DFunLike.congr_fun hd z⟩

include eA eB l in
theorem matrix94J2 (σ τ : Field.absoluteGaloisGroup K) :
    (∀ x : division W.variety.Points 3, σ • x.val = τ • x.val) ↔
    ∀ i j : Fin s,
      geo89Incl (AlgebraicClosure K) 3 (geo72Pair P W 3 (dualPair66B2 3 dual)
        (restrict76E3 W.variety σ (e (Pi.single i 1))) (e (Pi.single j 1))) =
      geo89Incl (AlgebraicClosure K) 3 (geo72Pair P W 3 (dualPair66B2 3 dual)
        (restrict76E3 W.variety τ (e (Pi.single i 1))) (e (Pi.single j 1))) := by
  exact matrix90H2 P W (dualPair66B2 3 dual) eA eB l e (right94J2 dual) σ τ

end Q473Plus.Effect.RankTables
