import ExactJoinLie19Polynomial
import ExactJoinLie19Columns

namespace Q473Plus.Lie.Greenberg
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {σ ι : Type} [Fintype σ] [DecidableEq σ]
  [Fintype ι] [DecidableEq ι]

noncomputable def selectedMatrix (F : ι → MvPolynomial σ ℤ) (c : ι → σ) :
    Matrix ι ι (MvPolynomial σ ℤ) := fun i j => pderiv (c j) (F i)

theorem selected_lift (F : ι → MvPolynomial σ ℤ) (c : ι → σ)
    (k n : ℕ) (x : σ → ℤ_[p]) (hk : 2*n ≤ k)
    (hD : ¬ (p : ℤ_[p])^n ∣ intEval x (selectedMatrix F c).det)
    (hx : ∀ i, (p : ℤ_[p])^k ∣ intEval x (F i)) :
    ∃ y, (∀ i, (p : ℤ_[p])^(k-n) ∣ y i - x i) ∧ ∀ i, intEval y (F i) = 0 := by
  let u := fun v : ι → ℤ_[p] => x + injectStep c v
  have hu : u 0 = x := by simp [u]
  have hc : Continuous u := continuous_const.add (continuous_injectStep c)
  let M := fun v : ι → ℤ_[p] => (selectedMatrix F c).map (intEval (u v))
  have eq (v : ι → ℤ_[p]) : (M v).det = intEval (u v) (selectedMatrix F c).det :=
    ((intEval (u v)).map_det (selectedMatrix F c)).symm
  have jclose (s : ℕ) (a b : ι → ℤ_[p]) (h : ∀ i, (p : ℤ_[p])^s ∣ b i - a i) :
      (p : ℤ_[p])^s ∣ (M b).det - (M a).det := by
    rw [eq,eq]
    apply intEval_close
    have hi := injectStep_dvd c (p : ℤ_[p]) s (b-a) h
    have h' : u b - u a = injectStep c (b-a) := by
      have e := injectStep_add c (b-a) a
      rw [sub_add_cancel] at e
      unfold u
      rw [e]
      abel
    intro j
    change (p : ℤ_[p])^s ∣ (u b - u a) j
    rw [h']
    exact hi j
  have error (s : ℕ) (a v : ι → ℤ_[p]) (h : ∀ i, (p : ℤ_[p])^s ∣ v i) (i : ι) :
      (p : ℤ_[p])^(2*s) ∣ intEval (u (a+v)) (F i) - intEval (u a) (F i) -
        (M a).mulVec v i := by
    have he := mv_taylor_dvd (p : ℤ_[p]) s (u a) (injectStep c v)
      (injectStep_dvd c _ _ _ h) (F i)
    rw [firstOrder,injectStep_dot] at he
    rw [show u (a+v) = u a + injectStep c v by unfold u; rw [injectStep_add,add_assoc]]
    exact he
  obtain ⟨v,hv,hz⟩ := multivariate_lift (fun a i => intEval (u a) (F i)) M
    (fun i => (intEval_continuous (F i)).comp hc) jclose error k n 0 hk
      (by rw [eq,hu]; exact hD) (by rw [hu]; exact hx)
  refine ⟨u v,?_,hz⟩
  intro i
  simp only [Pi.zero_apply,sub_zero] at hv
  simpa only [u,Pi.add_apply,add_sub_cancel_left] using injectStep_dvd c _ _ v hv i

end Q473Plus.Lie.Greenberg
