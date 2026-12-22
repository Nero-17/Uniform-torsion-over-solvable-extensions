import ExactJoinLie19Newton
import ExactJoinLie19Det
import ExactJoinLie19Compact

namespace Q473Plus.Lie.Greenberg

theorem multivariate_lift {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : (ι → ℤ_[p]) → ι → ℤ_[p]) (M : (ι → ℤ_[p]) → Matrix ι ι ℤ_[p])
    (hc : ∀ i, Continuous fun y => F y i)
    (jacClose : ∀ (s : ℕ) x y, (∀ i, (p : ℤ_[p])^s ∣ y i - x i) →
      (p : ℤ_[p])^s ∣ (M y).det - (M x).det)
    (error : ∀ (s : ℕ) x v, (∀ i, (p : ℤ_[p])^s ∣ v i) →
      ∀ i, (p : ℤ_[p])^(2*s) ∣ F (x+v) i - F x i - (M x).mulVec v i)
    (k n : ℕ) (x : ι → ℤ_[p]) (hk : 2*n ≤ k)
    (hD : ¬ (p : ℤ_[p])^n ∣ (M x).det)
    (hx : ∀ i, (p : ℤ_[p])^k ∣ F x i) :
    ∃ y, (∀ i, (p : ℤ_[p])^(k-n) ∣ y i - x i) ∧ ∀ i, F y i = 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; subst n; exact hD (by simp))
  have stages (j : ℕ) : ∃ y : ι → ℤ_[p],
      (∀ i, (p : ℤ_[p])^(k-n) ∣ y i - x i) ∧ ∀ i, (p : ℤ_[p])^(k+j) ∣ F y i := by
    induction j with
    | zero => exact ⟨x,by simp,hx⟩
    | succ j ih =>
      obtain ⟨y,hy,hr⟩ := ih
      have hDy : ¬ (p : ℤ_[p])^n ∣ (M y).det := by
        intro hd
        have hdiff := jacClose n x y (fun i =>
          (pow_dvd_pow _ (show n ≤ k-n by omega)).trans (hy i))
        exact hD (by simpa only [sub_sub_cancel] using dvd_sub hd hdiff)
      obtain ⟨d,hd⟩ := det_dvd_lower _ PadicInt.prime_p _ hDy
      obtain ⟨v,hv,_,hz⟩ := newton_increase (p : ℤ_[p]) (M y) (k+j) (n-1)
        (by omega) d hd.symm F y hr (error _ y)
      refine ⟨y+v,?_,fun i => (pow_dvd_pow _ (show k+j.succ ≤ 2*(k+j-(n-1)) by omega)).trans (hz i)⟩
      intro i
      rw [Pi.add_apply,add_sub_right_comm]
      exact dvd_add (hy i) ((pow_dvd_pow _ (show k-n ≤ k+j-(n-1) by omega)).trans (hv i))
  apply compact_approximation F hc x (k-n)
  intro m
  obtain ⟨y,hy,hz⟩ := stages m
  exact ⟨y,hy,fun i => (pow_dvd_pow _ (show m ≤ k+m by omega)).trans (hz i)⟩

end Q473Plus.Lie.Greenberg
