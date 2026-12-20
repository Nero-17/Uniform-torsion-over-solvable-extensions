import WordsProduct27
import WordsField27
namespace Q473Plus
open Surface
open Q473.Division Q473.ModelBridge Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

theorem leading_words_of_nonconstant_period
    (analytic : GeometricUniformisation) (quotients : HasFiniteQuotients)
    (poincare : PoincareDecomposition) (full : ∀ n : ℕ, 3 ≤ n → ∃ A : AbelianVariety ℚ, A.dim = n ∧
      ∃ ρ : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →*
          ∀ l : {i : ℕ // i.Prime}, primeBlock27 n l,
        Continuous ρ ∧ Function.Surjective ρ ∧
        ∀ (l : ℕ) [h : Fact l.Prime], ∃ C : LayerCoordinates l (Fin (2*n)) A.Points,
          ∀ σ, wordEmbed ℤ_[l] n (ρ σ ⟨l,h.out⟩) =
            LayerCoordinates.representation (Gal ℚ) C σ)
    (p : ℕ) [Fact p.Prime]

    {w : ℕ → ℕ} {q : ℕ} (bits : ∀ i, w i ≤ 1)
    (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (changes : ∃ i j, w i ≠ w j) :
    ∃ u n : ℕ, Nat.Coprime u n ∧ 0 < u ∧ u < n ∧
      block w 0 q * n = (2 ^ q - 1) * u ∧
    ∃ A : AbelianVariety ℚ, A.dim = n ∧ ∀ r : ℕ, 30*n ≤ r → r % n = u →
    ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ E ∧
      ∃ (_ : NumberField ↥E) (P : PullbackModel A (baseSpecMap E))
        (B : AbelianVariety ↥E) (f : GroundMap P.variety B),
      P.variety.dim = n ∧ B.dim = n ∧ Nonempty (↥(geometricEndRing B) ≃+* ℤ) ∧ (∃ Q : PullbackModel B (geometricSpec ↥E).hom, SimpleOverClosure Q.variety) ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B P.variety, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h) := by
  let a := block w 0 q
  let b := 2 ^ q - 1
  have hb : 0 < b := Nat.sub_pos_of_lt (one_lt_pow₀ (by decide : (1 : ℕ) < 2) hq.ne')
  have hg : 0 < a.gcd b := Nat.gcd_pos_of_pos_right a hb
  have ha := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hd := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hn : 0 < b / a.gcd b := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hd
    exact hb.ne' hd.symm
  have hf : a * (b / a.gcd b) = b * (a / a.gcd b) := by
    calc
      _ = (a / a.gcd b * a.gcd b) * (b / a.gcd b) := by rw [ha]
      _ = (b / a.gcd b * a.gcd b) * (a / a.gcd b) := by ac_rfl
      _ = _ := by rw [hd]
  have hc : Nat.Coprime (a / a.gcd b) (b / a.gcd b) :=
    Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨hu, hun⟩ := reduced_bounds bits period hq changes hn hf
  refine ⟨_, _, hc, hu, hun, hf, ?_⟩
  exact leading_words_from_prime_product analytic quotients poincare full p
    bits period hq hc changes hn hf

end Q473Plus
