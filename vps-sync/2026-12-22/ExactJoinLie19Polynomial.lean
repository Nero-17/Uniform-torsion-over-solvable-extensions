import ExactJoinLie19Hensel
import ExactJoinLie19Taylor

namespace Q473Plus.Lie.Greenberg
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def intEval (x : σ → ℤ_[p]) : MvPolynomial σ ℤ →+* ℤ_[p] :=
  eval₂Hom (Int.castRingHom ℤ_[p]) x

theorem intEval_continuous (f : MvPolynomial σ ℤ) :
    Continuous (fun x : σ → ℤ_[p] => intEval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [intEval]; exact continuous_const
  | add f g hf hg =>
    simp only [map_add]
    exact hf.add hg
  | mul_X f j hf =>
    have he : ∀ x : σ → ℤ_[p], intEval x (X j) = x j := by intro x; simp [intEval]
    simp only [map_mul,he]
    exact hf.mul (continuous_apply j)

theorem intEval_close (f : MvPolynomial σ ℤ) (s : ℕ) (x y : σ → ℤ_[p])
    (h : ∀ i, (p : ℤ_[p])^s ∣ y i - x i) :
    (p : ℤ_[p])^s ∣ intEval y f - intEval x f := by
  have dv := mv_taylor_dvd (p : ℤ_[p]) s x (y-x) h f
  rw [add_sub_cancel] at dv
  have dl := firstOrder_dvd (p : ℤ_[p]) s x (y-x) h f
  have hs := dvd_add ((pow_dvd_pow (p : ℤ_[p]) (show s ≤ 2*s by omega)).trans dv) dl
  rw [sub_add_cancel] at hs
  exact hs

noncomputable def jacMatrix (F : σ → MvPolynomial σ ℤ) : Matrix σ σ (MvPolynomial σ ℤ) :=
  fun i j => pderiv j (F i)

theorem polynomial_lift (F : σ → MvPolynomial σ ℤ) (k n : ℕ) (x : σ → ℤ_[p])
    (hk : 2*n ≤ k) (hD : ¬ (p : ℤ_[p])^n ∣ intEval x (jacMatrix F).det)
    (hx : ∀ i, (p : ℤ_[p])^k ∣ intEval x (F i)) :
    ∃ y, (∀ i, (p : ℤ_[p])^(k-n) ∣ y i - x i) ∧ ∀ i, intEval y (F i) = 0 := by
  let M := fun y : σ → ℤ_[p] => (jacMatrix F).map (intEval y)
  have eq (y : σ → ℤ_[p]) : (M y).det = intEval y (jacMatrix F).det :=
    ((intEval y).map_det (jacMatrix F)).symm
  apply multivariate_lift (fun y i => intEval y (F i)) M
    (fun i => intEval_continuous (F i)) _ _ k n x hk (by rw [eq]; exact hD) hx
  · intro s a b h
    rw [eq,eq]
    exact intEval_close _ _ _ _ h
  · intro s y v hv i
    exact mv_taylor_dvd (p : ℤ_[p]) s y v hv (F i)

end Q473Plus.Lie.Greenberg
