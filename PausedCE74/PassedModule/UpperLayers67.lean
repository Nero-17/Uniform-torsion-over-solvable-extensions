import Upper26

namespace Cartier473
open scoped Pointwise

theorem upperReturn67 {A B : Type*} [CommRing A] [CommRing B]
    (ρ : A →+* B) (hs : Function.Surjective ρ)
    (I H J : Ideal A) (hk : RingHom.ker ρ = J) (n r : ℕ)
    (hu : I ^ n ≤ H ⊔ J) :
    (Ideal.map ρ I) ^ (n * r) ≤ (Ideal.map ρ H) ^ r ∧
    I ^ (n * r) ⊔ J ≤ H ^ r ⊔ J := by
  change Ideal.comap ρ (⊥ : Ideal B) = J at hk
  have hb : (Ideal.map ρ I) ^ n ≤ Ideal.map ρ H := by
    rw [← Ideal.map_pow]
    apply Ideal.map_le_iff_le_comap.mpr
    rw [Ideal.comap_map_of_surjective ρ hs, hk]
    exact hu
  have h : (Ideal.map ρ I) ^ (n * r) ≤ (Ideal.map ρ H) ^ r := by
    rw [pow_mul]
    exact pow_le_pow_left' hb r
  refine ⟨h, ?_⟩
  rw [← Ideal.map_pow, ← Ideal.map_pow] at h
  have hc : Ideal.comap ρ (Ideal.map ρ (I ^ (n * r))) ≤
      Ideal.comap ρ (Ideal.map ρ (H ^ r)) := by
    intro x hx
    exact h hx
  rw [Ideal.comap_map_of_surjective ρ hs, Ideal.comap_map_of_surjective ρ hs, hk] at hc
  exact hc

theorem upperLayers67 {ι k A B : Type} [DecidableEq ι] [CommRing k] [CommRing A]
    [CommRing B] [DecidableEq (MvPolynomial ι k)] (j : ι)
    (φ : MvPolynomial ι k →+* A) (hp : φ (MvPolynomial.X j) = 1)
    (K J : Ideal (MvPolynomial ι k)) (L : MvPolynomial ι k)
    (g : Finset (MvPolynomial ι k)) (N D r : ℕ)
    (gen : Ideal.span (↑g : Set (MvPolynomial ι k)) = K)
    (deg : ∀ a ∈ g ^ (2 * N), ∃ d ≤ D, a.IsHomogeneous d)
    (test : ∀ a : MvPolynomial ι k, a.IsHomogeneous D →
      a ∈ K ^ (2 * N) → a ∈ Ideal.span {L} ⊔ J)
    (ρ : A →+* B) (hs : Function.Surjective ρ)
    (hk : RingHom.ker ρ = Ideal.map φ J) :
    (Ideal.map ρ (Ideal.map φ K)) ^ (2 * N * r) ≤
      (Ideal.map ρ (Ideal.span {φ L})) ^ r ∧
    (Ideal.map φ K) ^ (2 * N * r) ⊔ Ideal.map φ J ≤
      (Ideal.span {φ L}) ^ r ⊔ Ideal.map φ J :=
  upperReturn67 ρ hs _ _ _ hk (2 * N) r (upper26 j φ hp K J L g N D gen deg test)

end Cartier473

