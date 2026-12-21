import CadFrameDegreeUnion2970

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

theorem frameChartUnion2970 {g d p : ℕ} [Fact p.Prime]
    {J : Type*} [Finite J] (A : J → Type*) [∀ j, CommRing (A j)] [∀ j, Algebra ℚ (A j)]
    (Y : ∀ j, ∀ i : Member g d, Set (A j →ₐ[ℚ] i.K))
    (ρ : ∀ i : Member g d, (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K) →*
      Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])
    (layers : ∀ j, ∀ m n : ℕ, 0 < m → 0 < n → m * n ≤ d →
      ∃ R : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])), R.Finite ∧
        ∀ (i : Member g d) (v : A j →ₐ[ℚ] i.K), v ∈ Y j i →
          Module.finrank ℚ (evaluationResidue1113 v) = m →
          Module.finrank (evaluationResidue1113 v) i.K = n →
          ∃ H ∈ R, ∃ a : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p],
            (ρ i).range = H.map (MulAut.conj a).toMonoidHom) :
    ∃ R : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])), R.Finite ∧
      ∀ i : Member g d, (∃ j, (Y j i).Nonempty) →
        ∃ H ∈ R, ∃ a : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p],
          (ρ i).range = H.map (MulAut.conj a).toMonoidHom := by
  classical
  have chart (j : J) := frameDegreeUnion2970 (Y j) (fun i _ => (ρ i).range) (layers j)
  choose R spec using chart
  refine ⟨⋃ j, R j, Set.finite_iUnion (fun j => (spec j).1), ?_⟩
  rintro i ⟨j, v, hv⟩
  obtain ⟨H, hH, a, ha⟩ := (spec j).2 i v hv
  exact ⟨H, Set.mem_iUnion.mpr ⟨j, hH⟩, a, ha⟩

end Q473Plus.Cad
