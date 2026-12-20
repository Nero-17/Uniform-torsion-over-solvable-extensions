import ExactJoinLie19Grade

namespace Q473Plus.Exact
open PowerSeries

theorem LiePolynomial.wordDegree {K : Type} [Field K] {n : ℕ} (u : LiePolynomial K n) :
    WordDegree K n (u.eval (FreeAlgebra.ι K false) (FreeAlgebra.ι K true)) := by
  induction u with
  | generator a =>
    cases a with
    | first => exact .letter false
    | second => exact .letter true
    | negFirst => simpa [LiePolynomial.eval,DynkinLetter.eval] using
        (WordDegree.letter (K := K) false).smul (-1)
    | negSecond => simpa [LiePolynomial.eval,DynkinLetter.eval] using
        (WordDegree.letter (K := K) true).smul (-1)
  | zero n => exact .zero n
  | add u v hu hv => exact hu.add hv
  | scale c u hu => exact hu.smul c
  | @bracket m n u v hu hv =>
    exact (hu.mul hv).sub (by simpa only [Nat.add_comm n m] using hv.mul hu)

variable {p : ℕ} [Fact p.Prime]

theorem LieLogSeries.wordHomogeneous {f : PowerSeries (TwoLetters p)}
    (h : LieLogSeries p f) : WordHomogeneous f := by
  have hc : coeff 0 (f-1) = 0 := by rw [map_sub,h.1]; simp
  have pos (n : ℕ) : WordDegree ℚ_[p] n (coeff n (f-1)) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n = 0
      · subst n
        rw [hc]
        exact .zero _
      obtain ⟨u,hu⟩ := h.2 n
      have hg := u.wordDegree
      rw [← hu,logPart_split_one p f n (Nat.pos_of_ne_zero hn)] at hg
      have hs : WordDegree ℚ_[p] n (∑ k ∈ Finset.Icc 2 n,
          ((-1 : ℚ_[p]) ^ (k+1) / k) • coeff n ((f-1)^k)) := by
        apply WordDegree.sum
        intro k hk
        exact .smul _ (graded_power_coeff (f-1) hc n ih k (Finset.mem_Icc.mp hk).1)
      simpa only [add_sub_cancel_right] using hg.sub hs
  intro n
  by_cases hn : n = 0
  · subst n
    rw [h.1]
    simpa using (WordDegree.scalar (K := ℚ_[p]) 1)
  simpa [coeff_one,hn] using pos n

/-- Reutenauer §3.1, (3.1.3) and Corollary 3.3 in the word-length completion. -/
structure GradedFreeLieReferences (p : ℕ) [Fact p.Prime] : Prop where
  inverse : ∀ (a : DynkinLetter) (n : ℕ),
    logPart p (expWordSeries p (FreeAlgebra.ι ℚ_[p] false) (FreeAlgebra.ι ℚ_[p] true)
      (.letter a)) n = if n = 1 then a.eval (FreeAlgebra.ι ℚ_[p] false)
        (FreeAlgebra.ι ℚ_[p] true) else 0
  closed : ∀ f g : PowerSeries (TwoLetters p), WordHomogeneous f → WordHomogeneous g →
    LieLogSeries p f → LieLogSeries p g → LieLogSeries p (f*g)

theorem GradedFreeLieReferences.toFreeLie (r : GradedFreeLieReferences p) :
    FreeLieReferences p where
  inverse := r.inverse
  closed f g hf hg := r.closed f g hf.wordHomogeneous hg.wordHomogeneous hf hg

#print axioms LieLogSeries.wordHomogeneous
#print axioms GradedFreeLieReferences.toFreeLie
end Q473Plus.Exact
