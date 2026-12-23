import Mathlib

noncomputable section
namespace Q473.CE74.Ordered889
open MvPolynomial

variable {K I J Y : Type} [Field K] [Fintype I] [Fintype J] [DecidableEq I]

abbrev Rows (I J : Type) (a : ℕ) := I × I × (Fin a → J)

def columns {R : Type} [Fintype R] (f : R → MvPolynomial I K) :=
  Finset.univ.biUnion fun r => (f r).support

def coeffArray {R : Type} [Fintype R] (f : R → MvPolynomial I K) :
    R × ↥(columns f) → K := fun p => (f p.1).coeff p.2.val

theorem word (d : I →₀ ℕ) (n : ℕ) (hd : n = ∑ i ∈ d.support, d i) :
    ∃ w : Fin n → I, ∀ x : I → K, (∏ k, x (w k)) = ∏ i, x i ^ d i := by
  classical
  have h : Fintype.card (Fin n) = Fintype.card (Σ i : I, Fin (d i)) := by
    simp only [Fintype.card_fin, Fintype.card_sigma]
    rw [hd]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi =>
      Finsupp.notMem_support_iff.mp hi
  let e := Fintype.equivOfCardEq h
  refine ⟨fun k => (e k).1, fun x => ?_⟩
  rw [show (∏ k, x (e k).1) = ∏ p : (Σ i : I, Fin (d i)), x p.1 from
    Fintype.prod_equiv e _ _ (fun _ => rfl), Fintype.prod_sigma]
  simp

theorem ordered (a b c : ℕ) (s : Y → K) (x : Y → I → K) (g : Y → J → K)
    (fixed : {j : I // ∃ y, x y j ≠ 0})
    (forms : ∀ (j : {j : I // ∃ y, x y j ≠ 0}) (i : I) (u : Fin a → J),
      ∃ f : MvPolynomial I K, f.IsHomogeneous (a*b+c) ∧
        ∀ y, eval (x y) f = s y * x y i * (∏ k, g y (u k)) * x y j.val ^ c) :
    ∃ (f : Rows I J a → MvPolynomial I K)
      (w : ↥(columns f) → Fin (a*b+c) → I),
      (∀ r, (f r).IsHomogeneous (a*b+c)) ∧
      ∀ y, ∀ r : Rows I J a,
        (∑ m : ↥(columns f), coeffArray f (r,m) * ∏ k, x y (w m k)) =
          s y * (x y r.1 * (x y r.2.1 ^ c * ∏ k, g y (r.2.2 k))) := by
  classical
  have full (r : Rows I J a) : ∃ p : MvPolynomial I K, p.IsHomogeneous (a*b+c) ∧
      ∀ y, eval (x y) p = s y * (x y r.1 * (x y r.2.1 ^ c * ∏ k, g y (r.2.2 k))) := by
    obtain ⟨i,j,u⟩ := r
    by_cases hj : ∃ y, x y j ≠ 0
    · obtain ⟨p,hp,he⟩ := forms ⟨j,hj⟩ i u
      refine ⟨p,hp,fun y => ?_⟩
      rw [he]
      ring
    by_cases hc : c = 0
    · obtain ⟨p,hp,he⟩ := forms fixed i u
      refine ⟨p,hp,fun y => ?_⟩
      rw [he]
      simp [hc, mul_assoc]
    refine ⟨0, isHomogeneous_zero _ _ _, fun y => ?_⟩
    have h : x y j = 0 := by by_contra hn; exact hj ⟨y,hn⟩
    simp [h,zero_pow hc]
  choose f hf he using full
  have hw (m : ↥(columns f)) : ∃ w : Fin (a*b+c) → I,
      ∀ z : I → K, (∏ k, z (w k)) = ∏ i, z i ^ m.val i := by
    obtain ⟨r,_,hr⟩ := Finset.mem_biUnion.mp m.property
    exact word m.val _ ((hf r).degree_eq_sum_deg_support hr)
  choose w hw' using hw
  refine ⟨f,w,hf,fun y r => ?_⟩
  rw [← he r y, eval_eq']
  simp only [coeffArray, hw']
  refine (Finset.sum_attach (columns f) (fun d => (f r).coeff d * ∏ i, x y i ^ d i)).trans ?_
  symm
  apply Finset.sum_subset
  · exact fun d hd => Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,hd⟩
  · intro d _ hd
    have h : (f r).coeff d = 0 := by
      by_contra hn
      exact hd (mem_support_iff.mpr hn)
    rw [h, zero_mul]

end Q473.CE74.Ordered889