import Mathlib

open MvPolynomial

namespace CE74.S04.R968B

variable {n : ℕ} {K : Type*} [Field K]

noncomputable def box (n d : ℕ) : Finset (Fin n →₀ ℕ) :=
  Finset.Iic (Finsupp.equivFunOnFinite.symm (fun _ : Fin n => d))

theorem in_box {p : MvPolynomial (Fin n) K} {m : Fin n →₀ ℕ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hm : m ∈ p.support) : m ∈ box n d := by
  unfold box
  apply Finset.mem_Iic.mpr
  intro i
  simpa using ((le_degreeOf_of_mem_support i hm).trans ((degreeOf_le_totalDegree p i).trans hp))

theorem box_ext {p q : MvPolynomial (Fin n) K} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d)
    (h : ∀ m ∈ box n d, p.coeff m = q.coeff m) : p = q := by
  ext m
  by_cases hm : m ∈ box n d
  · exact h m hm
  · have h₁ := mt (in_box (m := m) hp) hm
    have h₂ := mt (in_box (m := m) hq) hm
    rw [mem_support_iff, not_not] at h₁ h₂
    exact h₁.trans h₂.symm

/-- Bounded factors are uniquely specified by their finite coefficient arrays. -/
theorem array_injective (n d : ℕ) (K : Type*) [Field K] :
    Function.Injective (fun p : {f : MvPolynomial (Fin n) K // f.totalDegree ≤ d} =>
      fun m : ↥(box n d) => p.val.coeff m.val) := by
  intro p q e
  exact Subtype.ext (box_ext p.property q.property (fun m hm => congrFun e ⟨m, hm⟩))

def branch (p : MvPolynomial (Fin n) K) (d : ℕ) : Prop :=
  p.totalDegree < d ∧ 0 < p.totalDegree ∧
  ∃ m ∈ box n d, p.totalDegree = m.sum (fun _ e => e) ∧ p.coeff m ≠ 0

theorem branch_of_nonunit {p : MvPolynomial (Fin n) K} {d : ℕ}
    (hp : p ≠ 0) (hu : ¬ IsUnit p) (hd : p.totalDegree < d) : branch p d := by
  have hpos : 0 < p.totalDegree := by
    by_contra! hz
    have e := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hz)
    have hc : p.coeff 0 ≠ 0 := by
      intro z
      exact hp (e.trans (by rw [z, map_zero]))
    apply hu
    rw [e]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  have hne : p.support.Nonempty := by
    by_contra hn
    rw [totalDegree, Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sup_empty] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup p.support hne (fun m => m.sum (fun _ e => e))
  exact ⟨hd, hpos, m, in_box hd.le hm, he, mem_support_iff.mp hm⟩

def equations (p : MvPolynomial (Fin n) K) (d : ℕ) : Prop :=
  ∃ a b : MvPolynomial (Fin n) K, branch a d ∧ branch b d ∧
    ∀ m ∈ box n (d + d), p.coeff m = (a * b).coeff m

theorem criterion (p : MvPolynomial (Fin n) K) (d : ℕ)
    (hd : p.totalDegree = d) (hpos : 0 < d) :
    ¬ equations p d ↔ Irreducible p := by
  constructor
  · intro h
    refine ⟨fun u => ?_, ?_⟩
    · have e := (isUnit_iff_totalDegree_of_isReduced.mp u).2
      omega
    intro a b hab
    by_contra! hnu
    have hp : p ≠ 0 := by
      intro he
      rw [he, totalDegree_zero] at hd
      omega
    have ha : a ≠ 0 := fun e => hp (by rw [hab, e, zero_mul])
    have hb : b ≠ 0 := fun e => hp (by rw [hab, e, mul_zero])
    have hs := hd
    rw [hab, totalDegree_mul_of_isDomain ha hb] at hs
    have pa := (branch_of_nonunit ha hnu.1 (Nat.lt_succ_self _)).2.1
    have pb := (branch_of_nonunit hb hnu.2 (Nat.lt_succ_self _)).2.1
    exact h ⟨a, b, branch_of_nonunit ha hnu.1 (by omega),
      branch_of_nonunit hb hnu.2 (by omega), fun m _ => by rw [hab]⟩
  · rintro irr ⟨a, b, ha, hb, eqs⟩
    have he := box_ext (p := p) (q := a * b) (d := d + d)
      (by omega) ((totalDegree_mul a b).trans (Nat.add_le_add ha.1.le hb.1.le)) eqs
    rcases irr.isUnit_or_isUnit he with u | u
    · exact ha.2.1.ne' (isUnit_iff_totalDegree_of_isReduced.mp u).2
    · exact hb.2.1.ne' (isUnit_iff_totalDegree_of_isReduced.mp u).2

theorem geometric_criterion (p : MvPolynomial (Fin n) K) (d : ℕ)
    (hd : (p.map (algebraMap K (AlgebraicClosure K))).totalDegree = d) (hpos : 0 < d) :
    ¬ equations (p.map (algebraMap K (AlgebraicClosure K))) d ↔
      Irreducible (p.map (algebraMap K (AlgebraicClosure K))) :=
  criterion _ d hd hpos

end CE74.S04.R968B
