import CadFrameChartUnion2970
import CadCommonOpenImages

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

theorem frameChartCommon2970 {g d p : ℕ} [Fact p.Prime]
    {J : Type*} [Finite J] (A : J → Type*) [∀ j, CommRing (A j)] [∀ j, Algebra ℚ (A j)]
    (Y : ∀ j, ∀ i : Member g d, Set (A j →ₐ[ℚ] i.K))
    (ρ : ∀ i : Member g d, (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K) →*
      Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])
    (points : ∀ i : Member g d, ∃ j, (Y j i).Nonempty)
    (layers : ∀ j, ∀ m n : ℕ, 0 < m → 0 < n → m * n ≤ d →
      ∃ G : Subgroup (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p]),
        CompactSpace G ∧ ∃ U : Subgroup G, IsOpen (U : Set G) ∧
        ∀ (i : Member g d) (v : A j →ₐ[ℚ] i.K), v ∈ Y j i →
          Module.finrank ℚ (evaluationResidue1113 v) = m →
          Module.finrank (evaluationResidue1113 v) i.K = n →
          ∃ H : Subgroup G, U ≤ H ∧
            ∃ a : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p],
              (ρ i).range = (H.map G.subtype).map (MulAut.conj a).toMonoidHom) :
    ∃ R : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])), R.Finite ∧
      ∀ i : Member g d, ∃ H ∈ R, ∃ a : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p],
        (ρ i).range = H.map (MulAut.conj a).toMonoidHom := by
  classical
  have step (j : J) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hd : m * n ≤ d) :
      ∃ R : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])), R.Finite ∧
        ∀ (i : Member g d) (v : A j →ₐ[ℚ] i.K), v ∈ Y j i →
          Module.finrank ℚ (evaluationResidue1113 v) = m →
          Module.finrank (evaluationResidue1113 v) i.K = n →
          ∃ H ∈ R, ∃ a : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p],
            (ρ i).range = H.map (MulAut.conj a).toMonoidHom := by
    obtain ⟨G, compact, U, ho, spec⟩ := layers j m n hm hn hd
    letI : CompactSpace G := compact
    obtain ⟨fin, _⟩ := actualImagesOfCommonOpen34 U ho (fun H : Subgroup G => H)
      {H | U ≤ H} (fun _ h => h)
    refine ⟨_, fin.image (fun H => H.map G.subtype), ?_⟩
    intro i v hv em en
    obtain ⟨H, le, a, eq⟩ := spec i v hv em en
    exact ⟨_, ⟨H, ⟨H, le, rfl⟩, rfl⟩, a, eq⟩
  obtain ⟨R, fin, spec⟩ := frameChartUnion2970 A Y ρ step
  exact ⟨R, fin, fun i => spec i (points i)⟩

end Q473Plus.Cad
