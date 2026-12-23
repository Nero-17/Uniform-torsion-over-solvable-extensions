import Mathlib

open Polynomial
namespace Q473.S08Descent

variable {R K L : Type*} [CommRing R] [IsDomain R] [Field K] [Field L]
  [Algebra R L]

private lemma product_coeff (d : R) (hd : algebraMap R L d ≠ 0)
    (s : Multiset L) (hs : ∀ x ∈ s, IsIntegral R (x / algebraMap R L d)) :
    let q := (s.map fun x => (X - C x : L[X])).prod
    (∀ i, IsIntegral R (q.coeff i)) ∧
    (∀ i < s.card, IsIntegral R (q.coeff i / algebraMap R L d)) := by
  have h0 : IsIntegral R (0 : L) := by
    simpa only [map_zero] using (isIntegral_algebraMap (R := R) (A := L) (x := (0 : R)))
  have h1 : IsIntegral R (1 : L) := by
    simpa only [map_one] using (isIntegral_algebraMap (R := R) (A := L) (x := (1 : R))) 
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero]
    constructor
    · intro i
      rw [coeff_one]
      split <;> assumption
    · intro i hi
      omega
  | cons x s ih =>
    obtain ⟨a,b⟩ := ih (fun y hy => hs y (Multiset.mem_cons_of_mem hy))
    have u := hs x (Multiset.mem_cons_self x s)
    have v : IsIntegral R x := by
      simpa only [div_mul_cancel₀ _ hd] using u.mul (isIntegral_algebraMap (R := R) (A := L) (x := d))
    simp only [Multiset.map_cons, Multiset.prod_cons, sub_mul, Multiset.card_cons]
    constructor
    · intro i
      rw [coeff_sub, coeff_C_mul]
      apply IsIntegral.sub _ (v.mul (a i))
      cases i with
      | zero => rw [coeff_X_mul_zero]; exact h0
      | succ i => rw [coeff_X_mul]; exact a i
    · intro i hi
      rw [coeff_sub, coeff_C_mul, sub_div, mul_div_right_comm]
      apply IsIntegral.sub _ (u.mul (a i))
      cases i with
      | zero => rw [coeff_X_mul_zero, zero_div]; exact h0
      | succ i => rw [coeff_X_mul]; exact b i (by omega)

variable [IsIntegrallyClosed R] [Algebra R K] [IsFractionRing R K]
  [Algebra K L] [IsScalarTower R K L] [IsAlgClosed L]

include K in
theorem coeff_dvd (p : R[X]) (hp : p.Monic) (d : R) (hd : d ≠ 0)
    (h : ∀ x ∈ (p.map (algebraMap R L)).roots, IsIntegral R (x / algebraMap R L d))
    (i : ℕ) (hi : i < p.natDegree) : d ∣ p.coeff i := by
  let q := p.map (algebraMap R L)
  have hm : q.Monic := hp.map _
  have sp : q.Splits := IsAlgClosed.splits q
  have hdK : algebraMap R K d ≠ 0 := fun e => hd (IsFractionRing.injective R K (e.trans (map_zero _).symm))
  have hdL : algebraMap R L d ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply R K L]
    exact fun e => hdK ((algebraMap K L).injective (e.trans (map_zero _).symm))
  have hi' : i < q.roots.card := by
    rw [sp.natDegree_eq_card_roots.symm]
    rw [show q.natDegree = p.natDegree from hp.natDegree_map _]
    exact hi
  have z := (product_coeff d hdL q.roots h).2 i hi'
  rw [← sp.eq_prod_roots_of_monic hm] at z
  let y := algebraMap R K (p.coeff i) / algebraMap R K d
  have hy : IsIntegral R (algebraMap K L y) := by
    simpa only [y, q, coeff_map, map_div₀, ← IsScalarTower.algebraMap_apply R K L] using z
  have yi : IsIntegral R y := by
    obtain ⟨f,hf,he⟩ := hy
    refine ⟨f,hf,(algebraMap K L).injective ?_⟩
    change algebraMap K L (aeval y f) = algebraMap K L 0
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact he
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp yi
  refine ⟨r, IsFractionRing.injective R K ?_⟩
  rw [map_mul, hr, mul_comm]
  exact (div_mul_cancel₀ _ hdK).symm

end Q473.S08Descent
