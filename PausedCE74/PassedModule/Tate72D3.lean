import Tate70C3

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
  (left : ∀ a, (∀ d, b a d = 0) → a = 0)
  (e : (Fin s → ZMod 3) ≃+ ↥(division W.variety.Points 3))

include eA eB l left in
theorem hom72D3
    (f g : ↥(division W.variety.Points 3) →+ ↥(division W.variety.Points 3))
    (h : ∀ i j : Fin s,
      geo72Pair P W 3 b (f (e (Pi.single i 1))) (e (Pi.single j 1)) =
      geo72Pair P W 3 b (g (e (Pi.single i 1))) (e (Pi.single j 1))) : f = g := by
  have basis (i : Fin s) : f (e (Pi.single i 1)) = g (e (Pi.single i 1)) := by
    apply geo103_separate P W 3 b left (right70C3 b eA eB l left) e
    intro j
    rw [h i j]
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := e.surjective x
  apply e.symm.injective
  funext i
  let coord : (Fin s → ZMod 3) →+ ZMod 3 :=
    { toFun := fun v => v i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  let test (u : ↥(division W.variety.Points 3) →+ ↥(division W.variety.Points 3)) :=
    coord.comp (e.symm.toAddMonoidHom.comp (u.comp e.toAddMonoidHom))
  apply ext70C3 (test f) (test g) _ z
  intro j
  exact congrArg (fun y => e.symm y i) (basis j)

include eA eB l left in
theorem rigid72D3 (σ τ : AddAut ↥(division W.variety.Points 3))
    (h : ∀ i j : Fin s,
      geo72Pair P W 3 b (σ (e (Pi.single i 1))) (e (Pi.single j 1)) =
      geo72Pair P W 3 b (τ (e (Pi.single i 1))) (e (Pi.single j 1))) : σ = τ := by
  have eq := hom72D3 P W b eA eB l left e σ.toAddMonoidHom τ.toAddMonoidHom h
  exact AddEquiv.ext (fun x => DFunLike.congr_fun eq x)

end Q473Plus.Effect.RankTables
