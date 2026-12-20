import Mathlib

namespace Q473Plus.Effect.FiniteProof
open Polynomial

def signedFactors (z : ℤ) : Finset ℤ :=
  (Finset.Icc (-|z|) |z|).filter (fun d => d ∣ z)

theorem signedFactors_spec {d z : ℤ} (hz : z ≠ 0) :
    d ∈ signedFactors z ↔ d ∣ z := by
  rw [signedFactors,Finset.mem_filter,Finset.mem_Icc]
  refine ⟨And.right,fun hd => ⟨?_,hd⟩⟩
  have h : |d| ≤ |z| := Int.le_of_dvd (abs_pos.mpr hz) (by simpa using hd : |d| ∣ |z|)
  exact abs_le.mp h

theorem integer_interpolation {s : Finset ℤ} {f g : Polynomial ℤ}
    (hf : f.natDegree < s.card) (hg : g.natDegree < s.card)
    (eq : ∀ x ∈ s, f.eval x = g.eval x) : f = g := by
  by_contra ne
  have sub : s ⊆ (f - g).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (sub_ne_zero.mpr ne)]
    exact show (f - g).eval x = 0 by rw [eval_sub,eq x hx,sub_self]
  have bound := (Finset.card_le_card sub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (f - g)))
  exact (not_lt_of_ge bound) ((natDegree_sub_le f g).trans_lt (max_lt hf hg))

theorem kronecker_factor (p : Polynomial ℤ) (hp : p.Monic) (h1 : p ≠ 1)
    (red : ¬ Irreducible (p.map (algebraMap ℤ ℚ))) (s : Finset ℤ)
    (enough : p.natDegree / 2 < s.card) (nonroot : ∀ x ∈ s, p.eval x ≠ 0) :
    ∃ q : Polynomial ℤ, q.Monic ∧ q ∣ p ∧ 0 < q.natDegree ∧
      q.natDegree ≤ p.natDegree / 2 ∧ q.natDegree < p.natDegree ∧
      (∀ x ∈ s, q.eval x ∈ signedFactors (p.eval x)) ∧
      ∀ r : Polynomial ℤ, r.natDegree < s.card →
        (∀ x ∈ s, r.eval x = q.eval x) → r = q := by
  rw [← hp.irreducible_iff_irreducible_map_fraction_map,
    hp.irreducible_iff_lt_natDegree_lt h1] at red
  push Not at red
  obtain ⟨q,hq,hd,dv⟩ := red
  obtain ⟨pos,cap⟩ := Finset.mem_Ioc.mp hd
  refine ⟨q,hq,dv,pos,cap,by omega,?_,fun _ hr e => integer_interpolation hr
    (cap.trans_lt enough) e⟩
  intro x hx
  rw [signedFactors_spec (nonroot x hx)]
  obtain ⟨r,hr⟩ := dv
  exact ⟨r.eval x,by rw [hr,eval_mul]⟩

#print axioms kronecker_factor
end Q473Plus.Effect.FiniteProof
