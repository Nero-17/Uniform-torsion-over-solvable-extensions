import Q473Plus.Exact.DynkinLetters
import Q473Plus.Lie.Denominators

open Q473Plus.Exact Q473Plus.Lie
namespace Q473.TermDepth383

variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A]
    [Module ℚ_[p] A] [Module ℤ_[p] A]

theorem term_depth (F : ℤ → AddSubgroup A) (anti : Antitone F)
    (B : A →ₗ[ℤ_[p]] A →ₗ[ℤ_[p]] A) (b d : ℤ)
    (br : ∀ r s : ℤ, ∀ u ∈ F r, ∀ v ∈ F s, B u v ∈ F (r+s-b))
    (scale : ∀ a : ℚ_[p], a ≠ 0 → ∀ r : ℤ, ∀ z ∈ F r, a • z ∈ F (r+a.valuation))
    (x y : A) (hx : x ∈ F d) (hy : y ∈ F d) {n : ℕ} (t : DynkinTerm n) :
    t.value B x y ∈ F ((n : ℤ)*d - 3*n - ((n : ℤ)-1)*b) := by
  have letter (l : DynkinLetter) : l.eval x y ∈ F d := by
    cases l
    · exact hx
    · exact hy
    · exact (F d).neg_mem hx
    · exact (F d).neg_mem hy
  have word (zs : List DynkinLetter) :
      nested B (t.u.eval x y) (t.v.eval x y) (zs.map (DynkinLetter.eval x y)) ∈
        F (((zs.length : ℤ)+2)*d - ((zs.length : ℤ)+1)*b) := by
    induction zs with
    | nil =>
      simp only [List.map_nil, nested, List.length_nil, Nat.cast_zero]
      rw [show (0+2)*d - (0+1)*b = d+d-b by ring]
      exact br d d _ (letter t.u) _ (letter t.v)
    | cons z zs ih =>
      simp only [List.map_cons, nested, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [show ((zs.length : ℤ)+1+2)*d - ((zs.length : ℤ)+1+1)*b =
        d + (((zs.length : ℤ)+2)*d - ((zs.length : ℤ)+1)*b) - b by ring]
      exact br d _ _ (letter z) _ ih
  have hlen : (t.zs.length : ℤ) + 2 = n := by exact_mod_cast t.length
  have hword := word t.zs
  rw [hlen, show (t.zs.length : ℤ)+1 = (n : ℤ)-1 by omega] at hword
  have ne : (t.denominator : ℚ_[p]) ≠ 0 := by exact_mod_cast t.denominator_pos.ne'
  have cost : multiplicity p t.denominator ≤ 3*n :=
    word_cost p t.blocks t.weight t.positive t.bound
  have hs := scale _ (inv_ne_zero ne) _ _ hword
  rw [Padic.valuation_inv, Padic.valuation_natCast] at hs
  exact anti (by omega) hs

#print axioms term_depth
end Q473.TermDepth383
