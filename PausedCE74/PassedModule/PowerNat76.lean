import Power11
open MvPolynomial
namespace Cartier473
variable {σ k B C : Type*} [CommRing k] [DecidableEq σ] [CommRing B] [CommRing C]
theorem powerNat76_overlap (i j : σ)
    (r : MvPolynomial {l : σ // l ≠ j} k →+* B)
    (unit : IsUnit (r (dehom11 k j (X i))))
    (J : Ideal (MvPolynomial σ k)) (a : MvPolynomial σ k)
    (clear : ∃ m : ℕ, X i ^ m * a ∈ J) :
    r (dehom11 k j a) ∈ Ideal.map r (Ideal.map (dehom11 k j) J) := by
  obtain ⟨m, hm⟩ := clear
  have h := Ideal.mem_map_of_mem r (Ideal.mem_map_of_mem (dehom11 k j) hm)
  simp only [map_mul, map_pow] at h
  obtain ⟨u, hu⟩ := unit.pow m
  rw [← hu] at h
  simpa only [← mul_assoc, Units.inv_mul, one_mul] using
    (Ideal.map r (Ideal.map (dehom11 k j) J)).mul_mem_left (↑(u⁻¹) : B) h

theorem powerNat76_polarized (i j : σ)
    (r : MvPolynomial {l : σ // l ≠ j} k →+* B)
    (unit : IsUnit (r (dehom11 k j (X i))))
    (p : B →+* C) (J : Ideal (MvPolynomial σ k))
    (L a : MvPolynomial σ k) (d e : ℕ)
    (ha : a.IsHomogeneous d) (hL : L.IsHomogeneous e)
    (clear : ∃ m : ℕ, X i ^ m * a ∈ J) :
    (L * a).IsHomogeneous (e + d) ∧
    p (r (dehom11 k j (L * a))) ∈
      Ideal.map p (Ideal.map r (Ideal.map (dehom11 k j) J)) := by
  refine ⟨hL.mul ha, Ideal.mem_map_of_mem p ?_⟩
  simp only [map_mul]
  exact (Ideal.map r (Ideal.map (dehom11 k j) J)).mul_mem_left _
    (powerNat76_overlap i j r unit J a clear)
end Cartier473
