import Tate80F2

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
open Q473Plus.Cad.LevelThree

variable {K : Type} [Field K] {A B : AbelianVariety K}
  (P : BinaryProduct A B) (W : FinitePower P.variety 4)
  (b : ↥(division A.Points 3) →+ ↥(division B.Points 3) →+
    Additive (rootsOfUnity 3 (AlgebraicClosure K)))
  {r s : ℕ}
  (eA : (Fin r → ZMod 3) ≃+ ↥(division A.Points 3))
  (eB : (Fin r → ZMod 3) ≃+ ↥(division B.Points 3))
  (l : Additive (rootsOfUnity 3 (AlgebraicClosure K)) ≃+ ZMod 3)

include eA eB l in
theorem onto90H2 (inj : ∀ d t, (∀ a, b a d = b a t) → d = t)
    (φ : ↥(division A.Points 3) →+ Additive (rootsOfUnity 3 (AlgebraicClosure K))) :
    ∃ d, ∀ a, b a d = φ a := by
  let col (v : Fin r → ZMod 3) : (Fin r → ZMod 3) →+ ZMod 3 :=
    { toFun := fun z => l (b (eA z) (eB v))
      map_zero' := by simp
      map_add' := by intro x y; simp }
  let M (v : Fin r → ZMod 3) (i : Fin r) := col v (Pi.single i 1)
  have hi : Function.Injective M := by
    intro v w hv
    apply eB.injective
    apply inj
    intro a
    obtain ⟨z, rfl⟩ := eA.surjective a
    apply l.injective
    exact ext70C3 (col v) (col w) (fun i => congrFun hv i) z
  let target := l.toAddMonoidHom.comp (φ.comp eA.toAddMonoidHom)
  obtain ⟨v, hv⟩ := (Finite.surjective_of_injective hi) (fun i => target (Pi.single i 1))
  refine ⟨eB v, ?_⟩
  intro a
  obtain ⟨z, rfl⟩ := eA.surjective a
  apply l.injective
  exact ext70C3 (col v) target (fun i => congrFun hv i) z

variable
  (e : (Fin s → ZMod 3) ≃+ ↥(division W.variety.Points 3))

include eA eB l in
theorem matrix90H2 (inj : ∀ d t, (∀ a, b a d = b a t) → d = t) (σ τ : Field.absoluteGaloisGroup K) :
    (∀ x : division W.variety.Points 3, σ • x.val = τ • x.val) ↔
    ∀ i j : Fin s,
      geo89Incl (AlgebraicClosure K) 3 (geo72Pair P W 3 b
        (restrict76E3 W.variety σ (e (Pi.single i 1))) (e (Pi.single j 1))) =
      geo89Incl (AlgebraicClosure K) 3 (geo72Pair P W 3 b
        (restrict76E3 W.variety τ (e (Pi.single i 1))) (e (Pi.single j 1))) := by
  exact matrix80F2 P W b eA eB l (onto90H2 b eA eB l inj) e σ τ

end Q473Plus.Effect.RankTables


