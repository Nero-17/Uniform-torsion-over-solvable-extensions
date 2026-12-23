import Mathlib
import s08_2117_basisden

open Polynomial
namespace Q473Plus.S08

theorem quotient_eval2117 {R J K : Type*} [CommRing R] [Fintype J] [Field K]
    (f : R[X]) (hf : f.Monic) (hn : 0 < f.natDegree)
    (p : J → R[X]) (inv : J) (ψ : AdjoinRoot f →+* K)
    (P : K → ℤ → Prop) (v : K → ℤ)
    (zero : ∀ z, P 0 z)
    (ord : ∀ y : K, y ≠ 0 → ∀ z, P y z ↔ z ≤ v y)
    (add : ∀ y w z, P y z → P w z → P (y + w) z)
    (mul : ∀ y w a b, P y a → P w b → P (y * w) (a + b))
    (pow : ∀ y a, P y a → ∀ i : ℕ, P (y ^ i) ((i : ℤ) * a))
    (vp : ∀ y : K, y ≠ 0 → ∀ i : ℕ, v (y ^ i) = (i : ℤ) * v y)
    (vm : ∀ y w : K, y ≠ 0 → w ≠ 0 → v (y * w) = v y + v w)
    (q : K) (hq : q ≠ 0) (D E : ℕ) (C t : ℤ)
    (hB : 0 ≤ C * (t + 1)) (hQ : v q < C * (t + 1))
    (hc : ∀ i < f.natDegree, P ((ψ.comp (AdjoinRoot.of f)) (-f.coeff i) * q ^ D) 0)
    (hb : ∀ j i, i < f.natDegree →
      P ((ψ.comp (AdjoinRoot.of f)) ((p j %ₘ f).coeff i) * q ^ E) 0) :
    P (ψ (AdjoinRoot.root f)) (-(D : ℤ) * (C * (t + 1))) ∧
    P (ψ (AdjoinRoot.mk f (p inv)))
      (-((f.natDegree : ℤ) * D + E) * (C * (t + 1))) ∧
    ∀ j, P (ψ (AdjoinRoot.mk f (p j)))
      (-((f.natDegree : ℤ) * D + E) * (C * (t + 1))) := by
  let φ := ψ.comp (AdjoinRoot.of f)
  let x := ψ (AdjoinRoot.root f)
  let ev := ψ.comp (AdjoinRoot.mk f)
  have evalSum (r : R[X]) (n : ℕ) (hr : r.natDegree < n) :
      ev r = ∑ i ∈ Finset.range n, φ (r.coeff i) * x ^ i := by
    calc
      ev r = ev (∑ i ∈ Finset.range n, Polynomial.C (r.coeff i) * X ^ i) :=
        congrArg ev (r.as_sum_range_C_mul_X_pow' hr)
      _ = _ := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_pow]
        rfl
  have ef : ev f = 0 := by
    change ψ (AdjoinRoot.mk f f) = 0
    rw [AdjoinRoot.mk_self, map_zero]
  have root : x ^ f.natDegree =
      ∑ i ∈ Finset.range f.natDegree, φ (-f.coeff i) * x ^ i := by
    have h := evalSum f (f.natDegree + 1) (Nat.lt_succ_self _)
    rw [ef, Finset.sum_range_succ, hf.coeff_natDegree, map_one, one_mul] at h
    simp only [map_neg, neg_mul, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h.symm)
  have ne : f ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hn
    exact (lt_irrefl _ hn)
  have entry (j : J) : ψ (AdjoinRoot.mk f (p j)) =
      ∑ i ∈ Finset.range f.natDegree, φ ((p j %ₘ f).coeff i) * x ^ i := by
    calc
      ev (p j) = ev (p j %ₘ f) := by
        rw [Polynomial.modByMonic_eq_sub_mul_div, map_sub, map_mul, ef, zero_mul, sub_zero]
      _ = _ := evalSum _ _ (Polynomial.natDegree_modByMonic_lt (p j) hf ne)
  have bound := basisden2117 P v zero ord add mul pow vp vm x q hq f.natDegree D C t hB hQ
    (fun i => φ (-f.coeff i)) (fun _ => D) (fun _ _ => le_rfl) hc root E
    (fun j i => φ ((p j %ₘ f).coeff i)) inv hb
  refine ⟨bound.1, ?_, ?_⟩
  · rw [entry inv]
    exact bound.2.1
  · intro j
    rw [entry j]
    exact bound.2.2 j

#print axioms Q473Plus.S08.quotient_eval2117
end Q473Plus.S08
