import Q473.Division.GaloisPairing

/-! # Extracting the prime cyclotomic layer from a Weil pairing -/

namespace Q473.Division

variable {K : Type} [Field K] {p m : ℕ} [Fact p.Prime]

/-- An element of exact order p^k, with k positive, generates all p-th roots. -/
theorem exists_pow_eq_of_prime_power_order {k : ℕ}
    (ζ : (AlgebraicClosure K)ˣ) (hk : 0 < k) (horder : orderOf ζ = p ^ k)
    (z : AlgebraicClosure K) (hz : z ^ p = 1) :
    ∃ a : ℕ, (ζ : AlgebraicClosure K) ^ a = z := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  have hprim : IsPrimitiveRoot (ζ : AlgebraicClosure K) (p ^ k) :=
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr horder)
  have hz' : z ^ (p ^ k) = 1 := by
    obtain ⟨d, hd⟩ := dvd_pow_self p hk.ne'
    rw [hd, pow_mul, hz, one_pow]
  obtain ⟨a, _, ha⟩ := hprim.eq_pow_of_pow_eq_one hz'
  exact ⟨a, ha⟩

/-- A nontrivial value killed by p^m suffices, even when the polarization
degree is divisible by p. -/
theorem exists_pow_eq_of_nontrivial_prime_power
    (ζ : (AlgebraicClosure K)ˣ) (hne : ζ ≠ 1) (hpow : ζ ^ (p ^ m) = 1)
    (z : AlgebraicClosure K) (hz : z ^ p = 1) :
    ∃ a : ℕ, (ζ : AlgebraicClosure K) ^ a = z := by
  obtain ⟨k, _, horder⟩ :=
    (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (orderOf_dvd_of_pow_eq_one hpow)
  have hk : 0 < k := by
    apply Nat.pos_of_ne_zero
    intro hk
    rw [hk, pow_zero] at horder
    exact hne (orderOf_eq_one_iff.mp horder)
  exact exists_pow_eq_of_prime_power_order ζ hk horder z hz

variable {G : Type*} [Group G] {T : ℕ → Type*}
    (f : G →* Field.absoluteGaloisGroup K) (ρ : ∀ n, G →* Equiv.Perm (T n))
    (n : ℕ) (e : T n → T n → (AlgebraicClosure K)ˣ)
    (hequiv : ∀ g x y, (e (ρ n g x) (ρ n g y) : AlgebraicClosure K) =
      (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from f g) (e x y))
    (x y : T n) (hne : e x y ≠ 1) (hpow : e x y ^ (p ^ m) = 1)

include hequiv hne hpow

/-- Realizing powers of a single value gives the required equivariant pairing.
This form also applies when the torsion layer is represented as a subtype. -/
theorem HasPrimeEquivariantPairing.of_extracted_value
    (hpowers : ∀ a : ℕ, ∃ u v, e u v = e x y ^ a) :
    HasPrimeEquivariantPairing f ρ p := by
  refine ⟨n, fun u v => (e u v : AlgebraicClosure K), ?_, hequiv⟩
  intro z hz
  obtain ⟨a, ha⟩ := exists_pow_eq_of_nontrivial_prime_power (e x y) hne hpow z hz
  obtain ⟨u, v, huv⟩ := hpowers a
  refine ⟨u, v, ?_⟩
  change (e u v : AlgebraicClosure K) = z
  rw [huv, Units.val_pow_eq_pow_val, ha]

/-- Multiplication in the first variable realizes the required powers. -/
theorem HasPrimeEquivariantPairing.of_nsmul_left [SMul ℕ (T n)]
    (hleft : ∀ a : ℕ, e (a • x) y = e x y ^ a) :
    HasPrimeEquivariantPairing f ρ p :=
  HasPrimeEquivariantPairing.of_extracted_value f ρ n e hequiv x y hne hpow
    (fun a => ⟨a • x, y, hleft a⟩)

/-- Multiplication in the second variable realizes the required powers. -/
theorem HasPrimeEquivariantPairing.of_nsmul_right [SMul ℕ (T n)]
    (hright : ∀ a : ℕ, e x (a • y) = e x y ^ a) :
    HasPrimeEquivariantPairing f ρ p :=
  HasPrimeEquivariantPairing.of_extracted_value f ρ n e hequiv x y hne hpow
    (fun a => ⟨x, a • y, hright a⟩)

end Q473.Division
