import AtlasStrat23Projection

namespace Q473Plus.Effect.FiniteProof.Strat22
open MvPolynomial

variable {K B T L : Type} [Field K] [Field L] [Algebra K L]
    (E : List (MvPolynomial (B ⊕ T) K)) (g : MvPolynomial (B ⊕ T) K)

theorem chartEval_iff (y : B ⊕ T → L) :
    (∃ x : (MvPolynomial (Option (B ⊕ T)) K ⧸ chartIdeal E g) →ₐ[K] L,
      ∀ p : MvPolynomial (B ⊕ T) K,
      x (Ideal.Quotient.mkₐ K (chartIdeal E g) (rename some p)) = aeval y p) ↔
    (∀ p ∈ E, aeval y p = 0) ∧ aeval y g ≠ 0 := by
  constructor
  · rintro ⟨x,hx⟩
    have zero (p : MvPolynomial (Option (B ⊕ T)) K) (hp : p ∈ chartIdeal E g) :
        x (Ideal.Quotient.mkₐ K (chartIdeal E g) p) = 0 := by
      have he : Ideal.Quotient.mk (chartIdeal E g) p = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hp
      exact (congrArg x he).trans (map_zero x)
    constructor
    · intro p hp
      rw [← hx p]
      exact zero _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨p,hp,rfl⟩))
    · have he := zero (X none * rename some g - 1)
        (Ideal.subset_span (Set.mem_insert _ _))
      rw [map_sub, map_mul, map_one, map_sub, map_mul, map_one, hx g] at he
      intro hg
      simp [hg] at he
  · rintro ⟨hE,hg⟩
    let v : Option (B ⊕ T) → L := fun i => Option.elim i (aeval y g)⁻¹ y
    have ev (p : MvPolynomial (B ⊕ T) K) :
        aeval v (rename some p) = aeval y p := by
      have eq : (aeval v).comp (rename some) = (aeval y : MvPolynomial (B ⊕ T) K →ₐ[K] L) := by
        ext i
        simp [v]
      exact DFunLike.congr_fun eq p
    have ker : chartIdeal E g ≤ RingHom.ker (aeval v : MvPolynomial (Option (B ⊕ T)) K →ₐ[K] L) := by
      apply Ideal.span_le.mpr
      intro p hp
      rw [SetLike.mem_coe, RingHom.mem_ker]
      rcases hp with rfl | ⟨q,hq,rfl⟩
      · rw [map_sub, map_mul, map_one, aeval_X, ev]
        exact sub_eq_zero.mpr (inv_mul_cancel₀ hg)
      · exact (ev q).trans (hE q hq)
    exact ⟨Ideal.Quotient.liftₐ (chartIdeal E g) (aeval v) (fun p hp => ker hp), ev⟩

#print axioms chartEval_iff
end Q473Plus.Effect.FiniteProof.Strat22
