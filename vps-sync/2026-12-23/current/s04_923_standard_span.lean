import Mathlib

namespace Q473.CE74.Standard923
open MvPolynomial

variable {σ K : Type*} [Finite σ] [Field K]
variable (m : MonomialOrder σ) (J : Ideal (MvPolynomial σ K))

noncomputable def initial : Ideal (MvPolynomial σ K) :=
  Ideal.span ((fun d => monomial d (1 : K)) ''
    (m.degree '' {b : MvPolynomial σ K | b ∈ J ∧ b ≠ 0}))

def standard : Set (σ →₀ ℕ) :=
  {d | monomial d (1 : K) ∉ initial m J}

noncomputable def residue (d : standard m J) : MvPolynomial σ K ⧸ J :=
  Ideal.Quotient.mkₐ K J (monomial d.val (1 : K))

theorem standard_span :
    Submodule.span K (Set.range (residue m J)) = ⊤ := by
  classical
  let B := {b : MvPolynomial σ K | b ∈ J ∧ b ≠ 0}
  have hu : ∀ b ∈ B, IsUnit (m.leadingCoeff b) := by
    intro b hb
    exact isUnit_iff_ne_zero.mpr (fun h => hb.2 (m.leadingCoeff_eq_zero_iff.mp h))
  apply top_unique
  intro x _
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨g, r, he, _, hr⟩ := MonomialOrder.div_set (m := m) hu f
  have hj : Finsupp.linearCombination (MvPolynomial σ K)
      (fun b : B => b.val) g ∈ J := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact J.sum_mem fun b _ => J.smul_mem (g b) b.property.1
  rw [he, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add]
  change Ideal.Quotient.mkₐ K J r ∈ _
  rw [r.as_sum, map_sum]
  apply Submodule.sum_mem
  intro d hd
  have hs : d ∈ standard m J := by
    intro hin
    have hmem : d ∈ (monomial d (1 : K)).support := by simp
    unfold initial at hin
    obtain ⟨_, ⟨b, hb, rfl⟩, hle⟩ :=
      (mem_ideal_span_monomial_image.mp hin) d hmem
    exact hr d hd b hb hle
  have h : Ideal.Quotient.mkₐ K J (monomial d (1 : K)) ∈
      Submodule.span K (Set.range (residue m J)) :=
    Submodule.subset_span ⟨⟨d, hs⟩, rfl⟩
  have h' := (Submodule.span K (Set.range (residue m J))).smul_mem (r.coeff d) h
  rw [← map_smul, smul_monomial, smul_eq_mul, mul_one] at h'
  exact h'

theorem standard_bound [Fintype (standard m J)] :
    FiniteDimensional K (MvPolynomial σ K ⧸ J) ∧
    Module.finrank K (MvPolynomial σ K ⧸ J) ≤ Fintype.card (standard m J) := by
  constructor
  · apply Module.Finite.of_fg_top
    rw [← standard_span m J]
    exact Submodule.fg_span (Set.finite_range _)
  · exact finrank_le_of_span_eq_top (standard_span m J)

#print axioms standard_span
#print axioms standard_bound
end Q473.CE74.Standard923
