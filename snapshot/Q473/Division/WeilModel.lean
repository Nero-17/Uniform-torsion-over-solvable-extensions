import Q473.Division.PairingTransport
import Q473.Division.Polarisation
import Q473.Division.WeilExtraction

/-! # Extracting a cyclotomic character from a polarisation and Weil duality -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety IntermediateField

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K] (H : Subgroup (Field.absoluteGaloisGroup K))
    (Y D : AbelianVariety (fixedField H))

/-- Pairing functions may be extended arbitrarily away from the N-torsion.
Only their restrictions to the actual torsion groups are used. -/
structure WeilLevel (N : ℕ) where
  value : Y.sections (fixedGeometricSpec H) → D.sections (fixedGeometricSpec H) →
    (AlgebraicClosure K)ˣ
  add_left : ∀ x y z, N • x = 0 → N • y = 0 → N • z = 0 →
    value (x + y) z = value x z * value y z
  separate : ∀ z, N • z = 0 → z ≠ 0 → ∃ y, N • y = 0 ∧ value y z ≠ 1
  natural : ∀ (s : H) x z, N • x = 0 → N • z = 0 →
    (value (Y.restrict (fixedSpecAction H s) x) (D.restrict (fixedSpecAction H s) z) :
      AlgebraicClosure K) =
      (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from s.val) (value x z)

/-- A polarisation, a reverse isogeny and the restricted Weil pairings. -/
structure PolarisedDuality where
  dual : AbelianVariety (fixedField H)
  polar : Y.sections (fixedGeometricSpec H) →+ dual.sections (fixedGeometricSpec H)
  back : dual.sections (fixedGeometricSpec H) →+ Y.sections (fixedGeometricSpec H)
  d : ℕ
  positive : 0 < d
  composite : ∀ x, back (polar x) = d • x
  equivariant : ∀ (s : H) x, polar (Y.restrict (fixedSpecAction H s) x) =
    dual.restrict (fixedSpecAction H s) (polar x)
  weil : ∀ N : ℕ, 0 < N → WeilLevel H Y dual N

theorem WeilLevel.nsmul_left {H : Subgroup (Field.absoluteGaloisGroup K)}
    {Y D : AbelianVariety (fixedField H)} {N : ℕ} (e : WeilLevel H Y D N)
    (x : Y.sections (fixedGeometricSpec H)) (z : D.sections (fixedGeometricSpec H))
    (hx : N • x = 0) (hz : N • z = 0) (a : ℕ) :
    e.value (a • x) z = e.value x z ^ a := by
  induction a with
  | zero =>
    rw [zero_smul, pow_zero]
    have h := e.add_left 0 0 z (smul_zero _) (smul_zero _) hz
    rw [zero_add] at h
    exact mul_left_cancel ((mul_one _).trans h).symm
  | succ a ih =>
    have ha : N • (a • x) = 0 := by rw [smul_comm, hx, smul_zero]
    rw [succ_nsmul, e.add_left _ _ _ ha hx hz, ih, pow_succ]

theorem polarised_model_pairing
    (p : ℕ) [Fact p.Prime] (L : PolarisedDuality H Y)
    (horder : ∀ m : ℕ, ∃ x : Y.sections (fixedGeometricSpec H), addOrderOf x = p ^ m) :
    FixedModelPairing H Y p := by
  have hp := (Fact.out : p.Prime)
  have grow (a : ℕ) : a < p ^ (a + 1) := by
    induction a with
    | zero => exact pow_pos hp.pos _
    | succ a ih =>
      rw [pow_succ p (a + 1)]
      have h := Nat.mul_le_mul_left (p ^ (a + 1)) (show 2 ≤ p from hp.two_le)
      omega
  let e := L.weil (p ^ (L.d + 1)) (pow_pos hp.pos _)
  obtain ⟨x, hx⟩ := horder (L.d + 1)
  have hx0 : p ^ (L.d + 1) • x = 0 := by rw [← hx, addOrderOf_nsmul_eq_zero]
  have hz0 : p ^ (L.d + 1) • L.polar x = 0 := by rw [← map_nsmul, hx0, map_zero]
  have hroot : ∀ y z, p ^ (L.d + 1) • y = 0 → p ^ (L.d + 1) • z = 0 →
      e.value y z ^ (p ^ (L.d + 1)) = 1 := by
    intro y z hy hz
    have h := e.nsmul_left y z hy hz 0
    rw [zero_smul, pow_zero] at h
    rw [← e.nsmul_left y z hy hz, hy, h]
  obtain ⟨y, hy, hne, hpow⟩ := exists_nontrivial_polarised_pairing
    L.polar L.back L.composite L.positive (grow L.d) e.value e.separate hroot x hx
  refine ⟨L.d, fun a b => (e.value a (L.polar b) : AlgebraicClosure K), ?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha⟩ := exists_pow_eq_of_nontrivial_prime_power
      (e.value y (L.polar x)) hne hpow z hz
    refine ⟨a • y, x, by rw [smul_comm, hy, smul_zero], hx0, ?_⟩
    change (e.value (a • y) (L.polar x) : AlgebraicClosure K) = z
    rw [e.nsmul_left _ _ hy hz0]
    exact ha
  · intro s a b ha hb
    have hpolar : p ^ (L.d + 1) • L.polar b = 0 := by rw [← map_nsmul, hb, map_zero]
    dsimp only
    rw [L.equivariant]
    exact e.natural s a (L.polar b) ha hpolar

end Q473.Division
