import ExactJoinLie19Generic

namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Q473Plus.Lie.Greenberg Greenberg.RawOps MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem minorValue_list_cast (G : List (MvPolynomial σ ℤ))
    (cols : List σ) (n : ℕ) (hn : n = cols.length) (hg : G.length = n) :
    minorValue G cols =
      (Matrix.of fun i j : Fin n =>
        pderiv (cols.get (Fin.cast hn j)) (G.get (Fin.cast hg.symm i))).det := by
  subst n
  rw [minorValue, dif_pos hg]
  rfl

theorem minorValue_ofFn_columns (G : List (MvPolynomial σ ℤ))
    (c : Fin G.length → σ) :
    minorValue G (List.ofFn c) =
      (Matrix.of fun i j : Fin G.length => pderiv (c j) (G.get i)).det := by
  rw [minorValue_list_cast G (List.ofFn c) G.length (by simp) rfl]
  congr 1
  ext i j
  simp

theorem genericMinor_of_selected_columns (F : Finset (MvPolynomial σ ℤ))
    (G : List (MvPolynomial σ ℤ)) (c : Fin G.length → σ)
    (sub : ∀ a ∈ G, a ∈ F)
    (det : (Matrix.of fun i j : Fin G.length => pderiv (c j) (G.get i)).det ∉
      (rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) F).comap
        (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)))
    (localGen : ∀ a ∈ F, ∃ q : MvPolynomial σ ℤ, q ∉
      (rational (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) F).comap
        (algebraMap (MvPolynomial σ ℤ) (MvPolynomial σ ℚ)) ∧
      q * a ∈ Ideal.span (G.toFinset : Set (MvPolynomial σ ℤ))) :
    GenericMinor F := by
  refine ⟨G, List.ofFn c, sub, ?_, localGen⟩
  rw [minorValue_ofFn_columns]
  exact det

end Q473Plus.Lie.Grid
