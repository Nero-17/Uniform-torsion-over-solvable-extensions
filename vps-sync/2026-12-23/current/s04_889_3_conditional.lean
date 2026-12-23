import Mathlib
import Q473Plus.Effect.Height

noncomputable section
namespace Q473Plus.Effect.Array889
open Height Height.AdmissibleAbsValues

variable {K : Type} [Field K] [AdmissibleAbsValues K]
variable {I J M : Type} [Finite I] [Finite J] [Fintype M]

def products {D : Type} (d : ℕ) (x : D → K) : (Fin d → D) → K :=
  fun w => ∏ k, x (w k)

theorem prod_ne {D : Type} (d : ℕ) {x : D → K} (hx : x ≠ 0) :
    products d x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  intro h
  have e := congrFun h (fun _ => i)
  exact pow_ne_zero d hi (by simpa [products] using e)

theorem prod_height {D : Type} [Finite D] (d : ℕ) {x : D → K} (hx : x ≠ 0) :
    logHeight (products d x) = (d : ℝ) * logHeight x := by
  have h := logHeight_fun_prod_eq (ι := fun _ : Fin d => D)
    (x := fun _ : Fin d => x) (fun _ => hx)
  unfold products
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

abbrev Rows (I J : Type) (a : ℕ) := I × I × (Fin a → J)

def entries (a c : ℕ) (x : I → K) (t : J → K) : Rows I J a → K :=
  fun r => x r.1 * ((x ^ c) r.2.1 * products a t r.2.2)

/-- Every generator can be selected independently, including repeated selections. -/
theorem entry_height (a c : ℕ) (x : I → K) (t : J → K)
    (hx : x ≠ 0) (ht : t ≠ 0) (s : K) (hs : s ≠ 0) :
    logHeight (s • entries a c x t) =
      (1 + (c : ℝ)) * logHeight x + (a : ℝ) * logHeight t := by
  have hc : x ^ c ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact fun e => pow_ne_zero c hi (congrFun e i)
  have hprod := prod_ne a ht
  have hpair : (fun z : I × (Fin a → J) => (x ^ c) z.1 * products a t z.2) ≠ 0 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hprod
    exact fun e => mul_ne_zero hi hj (congrFun e (i,j))
  rw [logHeight_smul_eq_logHeight _ hs]
  unfold entries
  rw [logHeight_fun_mul_eq hx hpair, logHeight_fun_mul_eq hc hprod,
    logHeight_pow, prod_height a ht]
  ring

/-- One column for each monomial, with its variables listed with multiplicity.
An arbitrary column order and a common subset of the full monomial list suffice. -/
theorem comparison (a b c : ℕ) (x : I → K) (t : J → K)
    (hx : x ≠ 0) (ht : t ≠ 0) (s : K) (hs : s ≠ 0)
    (w : M → Fin (a*b+c) → I) (A : Rows I J a × M → K)
    (eval : ∀ r : Rows I J a, (∑ m, A (r,m) * products (a*b+c) x (w m)) =
      s * (x r.1 * (x r.2.1 ^ c * ∏ k, t (r.2.2 k)))) :
    (1 + (c : ℝ)) * logHeight x + (a : ℝ) * logHeight t ≤
      ((a : ℝ)*b+c) * logHeight x +
        (logHeight A + (totalWeight K : ℝ) * Real.log (Nat.card M)) ∧
    logHeight (products b x) - logHeight t = (b : ℝ) * logHeight x - logHeight t ∧
    logHeight x ≤ (a : ℝ) * (logHeight (products b x) - logHeight t) +
      (logHeight A + (totalWeight K : ℝ) * Real.log (Nat.card M)) := by
  have e : (fun r => ∑ m, A (r,m) * (products (a*b+c) x ∘ w) m) =
      s • entries a c x t := funext eval
  have h := logHeight_linearMap_apply_le A (products (a*b+c) x ∘ w)
  rw [e, entry_height a c x t hx ht s hs] at h
  have hcol := logHeight_comp_le w (products (a*b+c) x)
  rw [prod_height _ hx] at hcol
  push_cast at hcol
  rw [prod_height b hx]
  exact ⟨by linarith only [h,hcol], rfl, by linarith only [h,hcol]⟩

/-- In the absolute normalization the combinatorial term has coefficient one. -/
theorem normalized {H T C : ℝ} {a b c : ℕ} (r : ℕ) (hr : 0 < r)
    (h : (1+(c : ℝ))*H + (a : ℝ)*T ≤ ((a : ℝ)*b+c)*H +
      (C + (r : ℝ)*Real.log (Nat.card M))) :
    (1+(c : ℝ))*(H/r) + (a : ℝ)*(T/r) ≤ ((a : ℝ)*b+c)*(H/r) +
      (C/r + Real.log (Nat.card M)) := by
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  have hq := div_le_div_of_nonneg_right h hp.le
  rw [add_div, add_div, add_div, mul_div_cancel_left₀ _ hp.ne'] at hq
  simpa only [mul_div_assoc] using hq

#print axioms comparison
#print axioms normalized
end Q473Plus.Effect.Array889
