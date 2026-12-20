import ExactJoinLie19Formula

namespace Q473Plus.Lie.Grid
open MvPolynomial
variable {σ : Type} [DecidableEq σ]

private theorem minor_get_eq (G : List (MvPolynomial σ ℤ)) (cols : List σ)
    (h : G.length = cols.length) (n : ℕ) (t : cols.length = n)
    (a : Fin n → MvPolynomial σ ℤ) (b : Fin n → σ)
    (ha : ∀ i, G.get (Fin.cast (h.trans t).symm i) = a i)
    (hb : ∀ j, cols.get (Fin.cast t.symm j) = b j) :
    minorValue G cols = (Matrix.of fun i j => pderiv (b j) (a i)).det := by
  subst n
  rw [minorValue,dite_eq_left h]
  congr 1
  apply Matrix.ext
  intro i j
  exact congrArg₂ (fun x y => pderiv x y) (hb j) (ha i)

theorem minor_ofFn {n : ℕ} (a : Fin n → MvPolynomial σ ℤ) (b : Fin n → σ) :
    minorValue (List.ofFn a) (List.ofFn b) =
      (Matrix.of fun i j => pderiv (b j) (a i)).det := by
  apply minor_get_eq _ _ (by simp) n (by simp) a b
  · intro i
    simp
  · intro i
    simp

theorem minor_outside_of_det {n : ℕ} {K : Type} [Field K]
    (φ : MvPolynomial σ ℤ →+* K) (a : Fin n → MvPolynomial σ ℤ) (b : Fin n → σ)
    (hn : (Matrix.of fun i j => φ (pderiv (b j) (a i))).det ≠ 0) :
    φ (minorValue (List.ofFn a) (List.ofFn b)) ≠ 0 := by
  rw [minor_ofFn, RingHom.map_det]
  exact hn

end Q473Plus.Lie.Grid

