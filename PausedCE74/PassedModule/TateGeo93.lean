import TateGeo103

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.Main Q473.PrimeBridge
open Q473Plus.Cad.LevelThree

variable {K : Type} [Field K] {A B : AbelianVariety K}
  (P : BinaryProduct A B) (W : FinitePower P.variety 4)
  (b : ↥(division A.Points 3) →+ ↥(division B.Points 3) →+
    Additive (rootsOfUnity 3 (AlgebraicClosure K)))
  {r : ℕ}

theorem geo93_galois_fixed
    (left : ∀ a, (∀ d, b a d = 0) → a = 0)
    (right : ∀ d, (∀ a, b a d = 0) → d = 0)
    (e : (Fin r → ZMod 3) ≃+ ↥(division W.variety.Points 3))
    (σ : Field.absoluteGaloisGroup K) :
    (∀ x : division W.variety.Points 3, σ • x.val = x.val) ↔
      ∀ i j : Fin r, ∀ y : division W.variety.Points 3,
        y.val = σ • (e (Pi.single i 1)).val →
        geo89Incl (AlgebraicClosure K) 3 (geo72Pair P W 3 b y (e (Pi.single j 1))) =
        geo89Incl (AlgebraicClosure K) 3
          (geo72Pair P W 3 b (e (Pi.single i 1)) (e (Pi.single j 1))) := by
  constructor
  · intro h i j y hy
    have he : y = e (Pi.single i 1) := Subtype.ext (hy.trans (h _))
    rw [he]
  · intro h x
    have fixed (i : Fin r) : σ • (e (Pi.single i 1)).val = (e (Pi.single i 1)).val := by
      let y : division W.variety.Points 3 := ⟨σ • (e (Pi.single i 1)).val, by
        change (3 : ℕ) • (σ • (e (Pi.single i 1)).val) = 0
        rw [smul_comm, show (3 : ℕ) • (e (Pi.single i 1)).val = 0 from
          (e (Pi.single i 1)).property, smul_zero]⟩
      exact congrArg Subtype.val (geo103_separate P W 3 b left right e y
        (e (Pi.single i 1)) (fun j => h i j y rfl))
    obtain ⟨z, rfl⟩ := e.surjective x
    have expand : z = ∑ i : Fin r, (z i).val • (Pi.single i 1 : Fin r → ZMod 3) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · change z j = (z j).val • ((Pi.single j 1 : Fin r → ZMod 3) j)
        rw [Pi.single_eq_same, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
      · intro i _ hij
        change (z i).val • ((Pi.single i 1 : Fin r → ZMod 3) j) = 0
        rw [Pi.single_eq_of_ne (Ne.symm hij), smul_zero]
      · simp
    let v : ↥(division W.variety.Points 3) →+ W.variety.Points := (division W.variety.Points 3).subtype
    change σ • v (e z) = v (e z)
    rw [expand, map_sum, map_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_nsmul, map_nsmul, smul_comm σ]
    exact congrArg (fun t : W.variety.Points => (z i).val • t) (fixed i)

end Q473Plus.Effect.RankTables


