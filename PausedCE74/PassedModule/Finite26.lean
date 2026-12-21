import Finite25
import SingleDegree13

open MvPolynomial
namespace Cartier473

theorem common_chart_degree26 {k ι : Type} [Field k] [Finite ι] [DecidableEq ι]
    (I J : Ideal (MvPolynomial ι k)) (cutoff : ℕ)
    (gi : ∀ a ∈ I, ∀ n : ℕ, homogeneousComponent n a ∈ I)
    (gj : ∀ a ∈ J, ∀ n : ℕ, homogeneousComponent n a ∈ J) :
    ∃ D ≥ cutoff, (∀ a : MvPolynomial ι k, a.IsHomogeneous D → (a ∈ I ↔ a ∈ J)) →
      ∀ i : ι, Ideal.map (dehom11 k i) I = Ideal.map (dehom11 k i) J := by
  obtain ⟨g, m, hg, dg⟩ := bounded_generators25 I gi
  obtain ⟨t, n, ht, dt⟩ := bounded_generators25 J gj
  refine ⟨max cutoff (max m n), le_max_left _ _, ?_⟩
  intro test i
  apply le_antisymm
  · apply pureChartLe13 i I J _ hg
    apply singleDegreeTest13 i (max cutoff (max m n)) I J _ hg
    · intro a ha
      obtain ⟨d, hd, hh⟩ := dg a ha
      exact ⟨d, by omega, hh⟩
    · exact fun a h => (test a h).mp
  · apply pureChartLe13 i J I _ ht
    apply singleDegreeTest13 i (max cutoff (max m n)) J I _ ht
    · intro a ha
      obtain ⟨d, hd, hh⟩ := dt a ha
      exact ⟨d, by omega, hh⟩
    · exact fun a h => (test a h).mpr

theorem ratio_pivot26 {k ι B : Type*} [CommRing k] [DecidableEq ι]
    [CommRing B] (i : ι) (z : ι → B) (u : B) (hu : z i * u = 1)
    (c : k →+* B) (j : ι) :
    eval₂Hom c (fun a : {a : ι // a ≠ i} => z a.val * u)
      (dehom11 k i (X j)) = z j * u := by
  by_cases hj : j = i
  · subst j
    rw [dehom11_pivot, map_one, hu]
  · rw [dehom11_other i j hj]
    simp

end Cartier473
