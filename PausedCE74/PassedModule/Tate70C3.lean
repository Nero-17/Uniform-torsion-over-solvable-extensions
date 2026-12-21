import TateGeo103

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge
open Q473Plus.Cad.LevelThree

theorem ext70C3 {r : ℕ} (f g : (Fin r → ZMod 3) →+ ZMod 3)
    (h : ∀ i : Fin r, f (Pi.single i 1) = g (Pi.single i 1))
    (z : Fin r → ZMod 3) : f z = g z := by
  have expand : z = ∑ i : Fin r, (z i).val • (Pi.single i 1 : Fin r → ZMod 3) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]
    · intro i _ hij
      simp [Pi.smul_apply, Pi.single_apply, hij, Ne.symm hij]
    · simp
  rw [expand, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_nsmul, map_nsmul, h i]

variable {K : Type} [Field K] {A B : AbelianVariety K}
  (b : ↥(division A.Points 3) →+ ↥(division B.Points 3) →+
    Additive (rootsOfUnity 3 (AlgebraicClosure K)))
  {r : ℕ}
  (eA : (Fin r → ZMod 3) ≃+ ↥(division A.Points 3))
  (eB : (Fin r → ZMod 3) ≃+ ↥(division B.Points 3))
  (l : Additive (rootsOfUnity 3 (AlgebraicClosure K)) ≃+ ZMod 3)

include eA eB l in
theorem right70C3 (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (d : division B.Points 3) (hd : ∀ a, b a d = 0) : d = 0 := by
  let row (v : Fin r → ZMod 3) : (Fin r → ZMod 3) →+ ZMod 3 :=
    l.toAddMonoidHom.comp ((b (eA v)).comp eB.toAddMonoidHom)
  let F (v : Fin r → ZMod 3) (i : Fin r) := row v (Pi.single i 1)
  have inj : Function.Injective F := by
    intro v w hv
    apply eA.injective
    apply sub_eq_zero.mp
    apply left
    intro y
    obtain ⟨z, rfl⟩ := eB.surjective y
    rw [map_sub, AddMonoidHom.sub_apply, sub_eq_zero]
    apply l.injective
    exact ext70C3 (row v) (row w) (fun i => congrFun hv i) z
  have onto : Function.Surjective F := Finite.surjective_of_injective inj
  obtain ⟨z, rfl⟩ := eB.surjective d
  suffices z = 0 by rw [this, map_zero]
  funext i
  let coord : (Fin r → ZMod 3) →+ ZMod 3 :=
    { toFun := fun v => v i, map_zero' := rfl, map_add' := fun _ _ => rfl }
  obtain ⟨v, hv⟩ := onto (fun j => coord (Pi.single j 1))
  have hz := ext70C3 (row v) coord (fun j => congrFun hv j) z
  change l (b (eA v) (eB z)) = z i at hz
  rw [hd, map_zero] at hz
  exact hz.symm

include eA eB l in
theorem fixed70C3 (P : BinaryProduct A B) (W : FinitePower P.variety 4)
    (left : ∀ a, (∀ d, b a d = 0) → a = 0) {s : ℕ}
    (e : (Fin s → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    (σ : AddAut ↥(division W.variety.Points 3)) (x : division W.variety.Points 3) :
    σ x = x ↔ ∀ j : Fin s,
      geo89Incl (AlgebraicClosure K) 3 (geo72Pair P W 3 b (σ x) (e (Pi.single j 1))) =
      geo89Incl (AlgebraicClosure K) 3 (geo72Pair P W 3 b x (e (Pi.single j 1))) :=
  geo103_fixed_iff P W 3 b left (right70C3 b eA eB l left) e σ x

end Q473Plus.Effect.RankTables
