import Power11

open MvPolynomial
namespace Cartier473

variable {k ι : Type*} [CommRing k] [DecidableEq ι]

theorem pureChartLe13 (i : ι) (I J : Ideal (MvPolynomial ι k))
    (g : Set (MvPolynomial ι k)) (gen : Ideal.span g = I)
    (test : ∀ a ∈ g, ∃ n : ℕ, X i ^ n * a ∈ J) :
    Ideal.map (dehom11 k i) I ≤ Ideal.map (dehom11 k i) J := by
  apply Ideal.map_le_iff_le_comap.mpr
  refine le_trans (le_of_eq gen.symm) (Ideal.span_le.mpr ?_)
  intro a ha
  obtain ⟨n, hn⟩ := test a ha
  change dehom11 k i a ∈ Ideal.map (dehom11 k i) J
  simpa only [map_mul, map_pow, dehom11_pivot, one_pow, one_mul] using
    Ideal.mem_map_of_mem (dehom11 k i) hn

theorem singleDegreeTest13 (i : ι) (D : ℕ) (I J : Ideal (MvPolynomial ι k))
    (g : Set (MvPolynomial ι k)) (gen : Ideal.span g = I)
    (degrees : ∀ a ∈ g, ∃ d ≤ D, a.IsHomogeneous d)
    (test : ∀ a : MvPolynomial ι k, a.IsHomogeneous D → a ∈ I → a ∈ J) :
    ∀ a ∈ g, ∃ n : ℕ, X i ^ n * a ∈ J := by
  intro a ha
  obtain ⟨d, hd, hh⟩ := degrees a ha
  have hx : (X i : MvPolynomial ι k).IsHomogeneous 1 := by apply isHomogeneous_X
  have hp : (X i ^ (D - d) * a).IsHomogeneous D := by
    simpa only [Nat.mul_one, Nat.one_mul, Nat.sub_add_cancel hd] using
      (hx.pow (D - d)).mul hh
  have hi : a ∈ I := (le_of_eq gen) (Ideal.subset_span ha)
  exact ⟨D - d, test _ hp (I.mul_mem_left _ hi)⟩

end Cartier473

