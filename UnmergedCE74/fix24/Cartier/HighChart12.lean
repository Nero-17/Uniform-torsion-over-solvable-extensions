import Power11
import Finite11

open MvPolynomial
namespace Cartier473

variable {k ι : Type} [Field k] [Finite ι] [DecidableEq ι]

theorem highChartLe12 (I J : Ideal (MvPolynomial ι k)) (i : ι) (D : ℕ)
    (graded : ∀ a ∈ I, ∀ n : ℕ, homogeneousComponent n a ∈ I)
    (test : ∀ n ≥ D, ∀ a ∈ I, a.IsHomogeneous n → a ∈ J) :
    Ideal.map (dehom11 k i) I ≤ Ideal.map (dehom11 k i) J := by
  obtain ⟨g, gen, hom⟩ := homogeneous_generators11 I graded
  apply Ideal.map_le_iff_le_comap.mpr
  refine le_trans (le_of_eq gen.symm) (Ideal.span_le.mpr ?_)
  intro a ha
  obtain ⟨d, hd⟩ := hom a ha
  have hx : (X i : MvPolynomial ι k).IsHomogeneous 1 := by apply isHomogeneous_X
  have hp : (X i ^ D * a).IsHomogeneous (D + d) := by
    simpa only [Nat.mul_one, Nat.one_mul] using (hx.pow D).mul hd
  have hi : a ∈ I := (le_of_eq gen) (Ideal.subset_span ha)
  have hj := test (D + d) (Nat.le_add_right D d) _ (I.mul_mem_left _ hi) hp
  change dehom11 k i a ∈ Ideal.map (dehom11 k i) J
  simpa only [map_mul, map_pow, dehom11_pivot, one_pow, one_mul] using
    Ideal.mem_map_of_mem (dehom11 k i) hj

theorem highChartEq12 (I J : Ideal (MvPolynomial ι k)) (i : ι) (D : ℕ)
    (gi : ∀ a ∈ I, ∀ n : ℕ, homogeneousComponent n a ∈ I)
    (gj : ∀ a ∈ J, ∀ n : ℕ, homogeneousComponent n a ∈ J)
    (test : ∀ n ≥ D, ∀ a : MvPolynomial ι k, a.IsHomogeneous n → (a ∈ I ↔ a ∈ J)) :
    Ideal.map (dehom11 k i) I = Ideal.map (dehom11 k i) J :=
  le_antisymm (highChartLe12 I J i D gi (fun n hn a ha h => (test n hn a h).mp ha))
    (highChartLe12 J I i D gj (fun n hn a ha h => (test n hn a h).mpr ha))

end Cartier473

