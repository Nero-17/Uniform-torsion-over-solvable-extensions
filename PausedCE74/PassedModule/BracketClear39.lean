import BracketLimit24
import DerivedDifference24

namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
variable {p d : ℕ} [Fact p.Prime]
local notation "M" => Matrix (Fin d) (Fin d) ℤ_[p]

theorem bracket_clear39 {ι : Type} [Fintype ι] (r : ι → M)
    (T : Submodule ℤ_[p] M) (h : ∀ i, ∃ n : ℕ, (p : ℤ_[p])^n • r i ∈ T) :
    ∃ c : ℕ, ∀ X ∈ Submodule.span ℤ_[p] (Set.range r), (p : ℤ_[p])^c • X ∈ T := by
  choose n hn using h
  let c := Finset.univ.sup n
  refine ⟨c, ?_⟩
  intro X hX
  induction hX using Submodule.span_induction with
  | mem X hX =>
    obtain ⟨i,rfl⟩ := hX
    have hi : n i ≤ c := Finset.le_sup (f := n) (Finset.mem_univ i)
    have ht := T.smul_mem ((p : ℤ_[p])^(c - n i)) (hn i)
    rwa [smul_smul, ← pow_add, Nat.sub_add_cancel hi] at ht
  | zero => rw [smul_zero]; exact T.zero_mem
  | add X Y _ _ hx hy => rw [smul_add]; exact T.add_mem hx hy
  | smul a X _ hx => rw [smul_comm]; exact T.smul_mem a hx

theorem bracket_span39 (S : Set M) (T : Submodule ℤ_[p] M)
    (h : ∀ X ∈ S, ∀ Y ∈ S, X * Y - Y * X ∈ T)
    (X Y : M) (hx : X ∈ Submodule.span ℤ_[p] S)
    (hy : Y ∈ Submodule.span ℤ_[p] S) : X * Y - Y * X ∈ T := by
  induction hx using Submodule.span_induction with
  | mem X hX =>
    induction hy using Submodule.span_induction with
    | mem Y hY => exact h X hX Y hY
    | zero => simp
    | add Y Z _ _ a b =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact T.add_mem a b
    | smul a Y _ hY =>
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      exact T.smul_mem a hY
  | zero => simp
  | add X Z _ _ a b =>
    rw [add_mul, mul_add, add_sub_add_comm]
    exact T.add_mem a b
  | smul a X _ hX =>
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    exact T.smul_mem a hX

theorem bracket_step39 (L S U : Set M) (c e : ℕ)
    (base : ∀ X ∈ L, (p : ℤ_[p])^c • X ∈ Submodule.span ℤ_[p]
      {Z | ∃ A ∈ L, ∃ B ∈ L, A * B - B * A = Z})
    (prev : ∀ X ∈ L, (p : ℤ_[p])^e • X ∈ Submodule.span ℤ_[p] S)
    (step : ∀ X ∈ S, ∀ Y ∈ S, X * Y - Y * X ∈ U) :
    ∀ X ∈ L, (p : ℤ_[p])^(c + 2*e) • X ∈ Submodule.span ℤ_[p] U := by
  intro X hX
  let T := Submodule.span ℤ_[p] U
  have aux : ∀ Z ∈ Submodule.span ℤ_[p] {Z : M | ∃ A ∈ L, ∃ B ∈ L, A * B - B * A = Z},
      (p : ℤ_[p])^(2*e) • Z ∈ T := by
    intro Z hz
    induction hz using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨A,ha,B,hb,rfl⟩ := hZ
      have hh := bracket_span39 S T
        (fun a ha b hb => Submodule.subset_span (step a ha b hb)) _ _ (prev A ha) (prev B hb)
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub] at hh
      rw [two_mul, pow_add]
      exact hh
    | zero => rw [smul_zero]; exact T.zero_mem
    | add A B _ _ a b => rw [smul_add]; exact T.add_mem a b
    | smul a A _ hA => rw [smul_comm]; exact T.smul_mem a hA
  rw [Nat.add_comm c, pow_add, mul_smul]
  exact aux _ (base X hX)

theorem bracket_detect39 (D : Subgroup Mˣ) (x : Fin d → ℤ_[p])
    (fixed : ∀ u ∈ D, u.val *ᵥ x = x) (L S : Set M) (e : ℕ)
    (inc : ∀ X ∈ L, (p : ℤ_[p])^e • X ∈ Submodule.span ℤ_[p] S)
    (approx : ∀ X ∈ S, ∃ A : ℕ → M, (∀ m : ℕ, ∃ u ∈ D, ∃ r : ℕ,
      u.val - 1 = (p : ℤ_[p])^r • A m) ∧ Tendsto A atTop (𝓝 X)) :
    ∀ X ∈ L, X *ᵥ x = 0 := by
  intro X hx
  apply scaled_ann_cancel24 X x e
  refine matrix_span_ann24 S x ?_ _ (inc X hx)
  intro Y hy
  obtain ⟨A,ha,hl⟩ := approx Y hy
  exact derived_difference_ann24 D x fixed Y A ha hl

end Q473Plus.Lie.Grid.Model
