import ExactJoinLie19Rectangular
import ExactJoinLie19Formula

namespace Q473Plus.Lie.Greenberg
open Q473Plus.Lie.Grid MvPolynomial

variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
    [DecidableEq (MvPolynomial σ ℤ)]

theorem list_lift (G : List (MvPolynomial σ ℤ)) (cols : List σ)
    (k n : ℕ) (x : σ → ℤ_[p]) (hk : 2*n ≤ k)
    (hD : ¬ (p : ℤ_[p])^n ∣ intEval x (minorValue G cols))
    (hx : ∀ f ∈ G.toFinset, (p : ℤ_[p])^k ∣ intEval x f) :
    ∃ y, (∀ i, (p : ℤ_[p])^(k-n) ∣ y i - x i) ∧ ∀ f ∈ G.toFinset, intEval y f = 0 := by
  by_cases h : G.length = cols.length
  · rw [minorValue,dite_eq_left h] at hD
    obtain ⟨y,hy,hz⟩ := selected_lift (fun i => G.get (Fin.cast h.symm i)) cols.get
      k n x hk hD (fun i => hx _ (List.mem_toFinset.mpr (List.get_mem _ _)))
    refine ⟨y,hy,?_⟩
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hf)
    exact hz (Fin.cast h i)
  · rw [minorValue,dite_eq_right h,map_zero] at hD
    exact (hD (dvd_zero _)).elim

end Q473Plus.Lie.Greenberg
