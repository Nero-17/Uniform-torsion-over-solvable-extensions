import Mathlib

namespace Q473.Jacobian1152

open MvPolynomial

variable {A B σ ι : Type*} [CommRing A] [CommRing B]

noncomputable def minor (F : ι → MvPolynomial σ A) {n : ℕ}
    (row : Fin n → ι) (col : Fin n → σ) : MvPolynomial σ A :=
  Matrix.det (Matrix.of fun i j : Fin n => pderiv (col j) (F (row i)))

theorem map_minor (φ : A →+* B) (F : ι → MvPolynomial σ A) {n : ℕ}
    (row : Fin n → ι) (col : Fin n → σ) :
    MvPolynomial.map φ (minor F row col) =
      minor (fun i => MvPolynomial.map φ (F i)) row col := by
  unfold minor
  refine ((MvPolynomial.map φ).map_det _).trans ?_
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  exact (MvPolynomial.pderiv_map (φ := φ) (i := col j) (f := F (row i))).symm

/-- The index type may enumerate all choices of rows and columns of a
fixed size, or any specified collection of minors of varying sizes. -/
theorem map_minor_ideal (φ : A →+* B) (F : ι → MvPolynomial σ A)
    {J : Type*} (n : J → ℕ) (row : ∀ j, Fin (n j) → ι)
    (col : ∀ j, Fin (n j) → σ) :
    Ideal.map (MvPolynomial.map φ)
      (Ideal.span (Set.range fun j => minor F (row j) (col j))) =
    Ideal.span (Set.range fun j =>
      minor (fun i => MvPolynomial.map φ (F i)) (row j) (col j)) := by
  rw [Ideal.map_span]
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, (map_minor φ F (row j) (col j)).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, ⟨j, rfl⟩, map_minor φ F (row j) (col j)⟩

end Q473.Jacobian1152
