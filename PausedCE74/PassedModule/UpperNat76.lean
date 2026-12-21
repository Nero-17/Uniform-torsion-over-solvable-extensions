import Mathlib

namespace Cartier473

variable {A B : Type*} [CommRing A] [CommRing B]

theorem upperPull76 (ρ : A →+* B) (hs : Function.Surjective ρ)
    (I H : Ideal A) (hu : Ideal.map ρ I ≤ Ideal.map ρ H) :
    I ⊔ RingHom.ker ρ ≤ H ⊔ RingHom.ker ρ := by
  have hc : Ideal.comap ρ (Ideal.map ρ I) ≤ Ideal.comap ρ (Ideal.map ρ H) := by
    intro x hx
    exact hu hx
  change I ⊔ Ideal.comap ρ (⊥ : Ideal B) ≤ H ⊔ Ideal.comap ρ (⊥ : Ideal B)
  simpa only [Ideal.comap_map_of_surjective ρ hs] using hc

theorem upperNat76 (ρ : A →+* B) (hs : Function.Surjective ρ)
    (I H : Ideal A) (N : ℕ)
    (hu : (Ideal.map ρ I) ^ (2 * N) ≤ Ideal.map ρ H) (r : ℕ) :
    I ^ (2 * N * r) ⊔ RingHom.ker ρ ≤ H ^ r ⊔ RingHom.ker ρ := by
  apply upperPull76 ρ hs
  rw [Ideal.map_pow, Ideal.map_pow, pow_mul]
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_succ]
    exact mul_le_mul' ih hu

theorem upperQuotient76 (I H J : Ideal A) (N : ℕ)
    (hu : (Ideal.map (Ideal.Quotient.mk J) I) ^ (2 * N) ≤
      Ideal.map (Ideal.Quotient.mk J) H) (r : ℕ) :
    I ^ (2 * N * r) ⊔ J ≤ H ^ r ⊔ J := by
  have hk : RingHom.ker (Ideal.Quotient.mk J) = J := by
    ext x
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [← hk]
  exact upperNat76 (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective I H N hu r

end Cartier473

