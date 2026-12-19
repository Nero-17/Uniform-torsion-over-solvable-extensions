import Q473Plus.Lie.IntrinsicPolynomial
namespace Q473Plus.Effect.Swap
open Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473Plus.Lie.Primes Q473.Variety

variable {g d : ℕ} {H : Member g d → Type} [∀ i, AddCommGroup (H i)]
    [∀ i : Member g d, Module.Free ℤ (MemberOrder i)]
    [∀ i : Member g d, Module.Finite ℤ (MemberOrder i)]
    (ρ : ∀ i, MemberOrder i →+* Module.End ℤ (H i))
    (b : ∀ i, H i ≃ₗ[ℤ] (Fin (2*g) → ℤ))
    (i : Member g d)


theorem member_order_data
    (geom : PoincareData i.variety (fun a : MemberOrder i => matrixAction (ρ i) (b i) a)) :
    let e := basisMatrices ρ b i
    (∀ y : Fin (Module.finrank ℤ (MemberOrder i)) → ℂ, ¬ Q473.Rank.hasRankOne (Q473.Rank.linComb e y)) ∧
    (∃ c : Fin (Module.finrank ℤ (MemberOrder i)) → ℤ,
       (1 : Matrix (Fin (2*g)) (Fin (2*g)) ℤ) = ∑ t, c t • e t) ∧
    (∀ j l, ∃ c : Fin (Module.finrank ℤ (MemberOrder i)) → ℤ, e j * e l = ∑ t, c t • e t) := by
  dsimp only
  have expand (r : MemberOrder i) : ∃ c : Fin (Module.finrank ℤ (MemberOrder i)) → ℤ,
      matrixAction (ρ i) (b i) r = ∑ t, c t • basisMatrices ρ b i t := by
    obtain ⟨c,hc⟩ := finBasis_generates (MemberOrder i) r
    refine ⟨c, ?_⟩
    rw [← hc, map_sum]
    simp only [map_zsmul, basisMatrices]
  have reg : RegularGenerators (basisMatrices ρ b i) :=
    (geom.split.regular i.nonCM).reindex (Module.finBasis ℤ (MemberOrder i))
  have exclude := Q473.Rank.no_rankOne_of_split_model (basisMatrices ρ b i)
    (fun L _ _ _ y => reg.hasRepeatedBlocks L y) ℂ
  refine ⟨exclude,?_,?_⟩
  · have one : matrixAction (ρ i) (b i) 1 = 1 := by
      apply Matrix.ext_of_mulVec_single
      intro k
      obtain ⟨x,hx⟩ := (b i).surjective (Pi.single k 1)
      rw [← hx, matrixAction_mulVec, map_one, Matrix.one_mulVec]
      rfl
    rw [← one]
    exact expand 1
  · intro s t
    let e := Module.finBasis ℤ (MemberOrder i)
    have mul : matrixAction (ρ i) (b i) (e s * e t) =
        basisMatrices ρ b i s * basisMatrices ρ b i t := by
      apply Matrix.ext_of_mulVec_single
      intro k
      obtain ⟨x,hx⟩ := (b i).surjective (Pi.single k 1)
      rw [← hx, ← Matrix.mulVec_mulVec]
      simp only [basisMatrices, matrixAction_mulVec, map_mul]
      rfl
    rw [← mul]
    exact expand _


end Q473Plus.Effect.Swap
