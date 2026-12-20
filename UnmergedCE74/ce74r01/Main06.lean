import ExactJoinFirst19Word
namespace Q473Plus
open Surface
open Q473.Division Q473.ModelBridge Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

theorem main06_same_field_digit_recovery
    (analytic : GeometricUniformisation) (quotients : HasFiniteQuotients)
    (poincare : PoincareDecomposition) (full : FullSymplecticExistence)
    (p : ℕ) [Fact p.Prime]

    {w : ℕ → ℕ} {q : ℕ} (bits : ∀ i, w i ≤ 1)
    (period : ∀ i, w (i + q) = w i) (hq : 0 < q) {u n : ℕ}
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) :
    ∃ A : AbelianVariety ℚ, A.dim = n ∧ ∀ r : ℕ, 30*n ≤ r → r % n = u →
    ∃ E : IntermediateField ℚ (AlgebraicClosure ℚ), FiniteDimensional ℚ E ∧
      ∃ (_ : NumberField ↥E) (P : PullbackModel A (baseSpecMap E))
        (B : AbelianVariety ↥E) (f : GroundMap P.variety B),
      P.variety.dim = n ∧ B.dim = n ∧ Nonempty (↥(geometricEndRing B) ≃+* ℤ) ∧ (∃ Q : PullbackModel B (geometricSpec ↥E).hom, SimpleOverClosure Q.variety) ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B P.variety, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer ↥E h)) * p ^ (2*n-2) =
          Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h)) * p ^ w h ∧
        (w h = 0 ↔ Nat.card (B.fieldTorsion (solvableLayer ↥E h)) * p ^ (2*n-2) =
          Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h))) := by
  obtain ⟨A, dim, run⟩ := leading_periodic_words_at_fraction analytic quotients poincare
    full p bits period hq cop hu hun frac
  refine ⟨A, dim, ?_⟩
  intro r large hr
  obtain ⟨E, fin, nf, P, B, f, dp, db, en, simple, ker, card, sur, dual, orders⟩ :=
    run r large hr
  letI : NumberField ↥E := nf
  refine ⟨E, fin, nf, P, B, f, dp, db, en, simple, ker, card, sur, dual, ?_⟩
  intro h
  rw [(orders h).1, (orders h).2, ← pow_add, ← pow_add]
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hpow : 0 < (2 : ℕ)^h := by positivity
  have hmul : 2*r ≤ 2*r*2^h := Nat.le_mul_of_pos_right _ hpow
  have he : 2*r*2^h - (2*n-2) + w h + (2*n-2) = 2*r*2^h + w h := by omega
  rw [he]
  refine ⟨rfl, ?_⟩
  constructor
  · intro hw
    rw [hw, add_zero]
  · intro eq
    have same := (pow_right_strictMono₀ hp).injective eq
    omega

end Q473Plus
