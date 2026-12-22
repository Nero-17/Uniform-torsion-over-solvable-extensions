import Q473Plus.Lie.SpectralFrame
namespace Q473Plus.Lie.Grid.Model
open Matrix Primes Nearby Q473Plus.Effect.Swap
variable {p D g d : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra ℚ_[p] F]
  [Algebra.IsAlgebraic ℚ_[p] F] {J : Type} [Fintype J] [DecidableEq J] {s : J → ℕ}

theorem int_dvd_log (p : ℕ) [Fact p.Prime] (m : ℤ) (hm : m ≠ 0) (hd : m.natAbs ≤ D) :
    (m : ℤ_[p]) ∣ (p : ℤ_[p]) ^ Nat.log p D := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨e,n,hn,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hm) p hp.ne_one
  have le := Nat.le_log_of_pow_le hp.one_lt
    ((Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (show p^e ∣ m.natAbs from ⟨n,eq⟩)).trans hd)
  have unit : IsUnit (n : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hn))
  have aux : (m.natAbs : ℤ_[p]) ∣ (p : ℤ_[p]) ^ Nat.log p D := by
    rw [eq,Nat.cast_mul,Nat.cast_pow]
    obtain ⟨b,hb⟩ := (show (n : ℤ_[p]) ∣ 1 from unit.dvd)
    apply dvd_trans _ (pow_dvd_pow (p : ℤ_[p]) le)
    exact ⟨b,by rw [mul_assoc,← hb,mul_one]⟩
  rw [← Int.cast_natCast] at aux
  rcases le_total 0 m with h|h
  · rwa [Int.natAbs_of_nonneg h] at aux
  · rw [← Int.natAbs_neg m, Int.natAbs_of_nonneg (neg_nonneg.mpr h), Int.cast_neg, neg_dvd] at aux
    exact aux

set_option maxHeartbeats 1600000 in
theorem integral_frame [CharZero F] (S : Set (Mat d p))
    (z : ∀ i, Fin (s i))
    (M : Matrix (Σ i, Fin (s i) × Fin (s i)) (Σ i, Fin (s i) × Fin (s i)) ℤ)
    (hm : M.det ≠ 0) (hd : M.det.natAbs ≤ D)
    (e : (Σ i, Fin (s i) × Fin (s i)) → Matrix (Fin d) (Fin d) ℤ)
    (one : ∃ c : (Σ i, Fin (s i) × Fin (s i)) → ℤ, (1 : Matrix (Fin d) (Fin d) ℤ) = ∑ t, c t • e t)
    (mul : ∀ i j, ∃ c : (Σ i, Fin (s i) × Fin (s i)) → ℤ, e i * e j = ∑ t, c t • e t)
    (hg : ∀ i j, M i j = Matrix.trace (e i * e j))
    (E : Subalgebra F (Matrix (Fin d) (Fin d) F)) (f : E ≃ₐ[F] Components s F)
    (he : ∀ t, (Int.castRingHom F).mapMatrix (e t) ∈ E)
    (hspan : ∀ a ∈ E, ∃ c : (Σ i, Fin (s i) × Fin (s i)) → F, a = ∑ t, c t • (Int.castRingHom F).mapMatrix (e t))
    (R : Matrix (Fin d × Fin d) (Fin d × Fin d) F)
    (hR : ∀ i j a b, R (i,j) (a,b) = ∑ t, (e t i a : F) *
      (∑ k, (((Int.castRingHom F).mapMatrix M)⁻¹ t k) * (e k j b : F)))
    (poly : swapPoly R (2*g) = 0)
    (mem : ∀ t : S, t.val.map ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])) ∈ E)
    (L : IntermediateField ℚ_[p] F) (O : LocalIntegers p L) :
    Nonempty (SplitFrame O S (Nat.log p D)) := by
  let V := spectralIntegers p F
  let G := (Int.castRingHom V).mapMatrix M
  have hG : (algebraMap V F).mapMatrix G = (Int.castRingHom F).mapMatrix M := by
    ext i j
    exact map_intCast (algebraMap V F) (M i j)
  refine spectral_frame S z G ?_ (fun t => (Int.castRingHom F).mapMatrix (e t))
    ?_ ?_ ?_ ?_ E f he hspan R ?_ poly mem L O
  · unfold G
    rw [← RingHom.map_det]
    simpa using map_dvd (spectralBase p F) (int_dvd_log p M.det hm hd)
  · obtain ⟨c,hc⟩ := one
    refine ⟨fun t => (c t : V),?_⟩
    simpa only [map_one,map_sum,map_zsmul,Int.cast_smul_eq_zsmul] using
      congrArg (Int.castRingHom F).mapMatrix hc
  · intro i j
    obtain ⟨c,hc⟩ := mul i j
    refine ⟨fun t => (c t : V),?_⟩
    simpa only [map_mul,map_sum,map_zsmul,Int.cast_smul_eq_zsmul] using
      congrArg (Int.castRingHom F).mapMatrix hc
  · intro i k j
    exact ⟨(e i k j : V),map_intCast (algebraMap V F) _⟩
  · intro i j
    rw [← map_mul]
    change algebraMap V F (M i j : V) = _
    rw [map_intCast,hg]
    simp only [Matrix.trace,Matrix.diag_apply,Int.cast_sum]
    rfl
  · intro i j a b
    rw [hG]
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact hR i j a b
end Q473Plus.Lie.Grid.Model
