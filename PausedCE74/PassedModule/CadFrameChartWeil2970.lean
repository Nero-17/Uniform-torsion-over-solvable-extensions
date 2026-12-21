import CadFrameChartUnion2970
import CadWeilRootOrbit
import CadCommonOpen25
import CadCommonOpenImages

namespace Q473Plus.Cad
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety

theorem frameChartWeil2970 {g d p : ℕ} [Fact p.Prime]
    {J : Type*} [Finite J] (A : J → Type*) [∀ j, CommRing (A j)] [∀ j, Algebra ℚ (A j)]
    (Y : ∀ j, ∀ i : Member g d, Set (A j →ₐ[ℚ] i.K))
    (ρ : ∀ i : Member g d, (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K) →*
      Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])
    (points : ∀ i : Member g d, ∃ j, (Y j i).Nonempty)
    {L V : Type} [Field L] [AddCommGroup V] [Module (ZMod 3) V] [_root_.Finite V]
    (pair : Member g d → V → V → rootsOfUnity 3 L)
    (layers : ∀ j, ∀ m n : ℕ, 0 < m → 0 < n → m * n ≤ d →
      ∀ b : Member g d, ∃ G : Subgroup (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p]),
        CompactSpace G ∧ ∃ s : Set G, s.Finite ∧ Dense (Subgroup.closure s : Set G) ∧
        ∀ (i : Member g d) (v : A j →ₐ[ℚ] i.K), v ∈ Y j i →
          Module.finrank ℚ (evaluationResidue1113 v) = m →
          Module.finrank (evaluationResidue1113 v) i.K = n →
          (∃ e : V ≃ₗ[ZMod 3] V, ∀ x y, pair i x y = pair b (e x) (e y)) →
          ∃ H : Subgroup G, IsOpen (H : Set G) ∧ H.index ≤ n ∧
            ∃ a : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p],
              (ρ i).range = (H.map G.subtype).map (MulAut.conj a).toMonoidHom) :
    ∃ R : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])), R.Finite ∧
      ∀ i : Member g d, ∃ H ∈ R, ∃ a : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p],
        (ρ i).range = H.map (MulAut.conj a).toMonoidHom := by
  classical
  obtain ⟨_, B, finB, cover, _⟩ := finite_weil_root_representatives2970 pair
  letI := finB.fintype
  have step (j : J) (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (hd : m * n ≤ d) :
      ∃ R : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])), R.Finite ∧
        ∀ (i : Member g d) (v : A j →ₐ[ℚ] i.K), v ∈ Y j i →
          Module.finrank ℚ (evaluationResidue1113 v) = m →
          Module.finrank (evaluationResidue1113 v) i.K = n →
          ∃ H ∈ R, ∃ a : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p],
            (ρ i).range = H.map (MulAut.conj a).toMonoidHom := by
    have orbit (b : B) :
        ∃ R : Set (Subgroup (Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p])), R.Finite ∧
          ∀ (i : Member g d) (v : A j →ₐ[ℚ] i.K), v ∈ Y j i →
            Module.finrank ℚ (evaluationResidue1113 v) = m →
            Module.finrank (evaluationResidue1113 v) i.K = n →
            (∃ e : V ≃ₗ[ZMod 3] V, ∀ x y, pair i x y = pair b.val (e x) (e y)) →
            ∃ H ∈ R, ∃ a : Matrix.GeneralLinearGroup (Fin (2 * g)) ℤ_[p],
              (ρ i).range = H.map (MulAut.conj a).toMonoidHom := by
      obtain ⟨G, compact, s, fs, dense, spec⟩ := layers j m n hm hn hd b.val
      letI : CompactSpace G := compact
      obtain ⟨U, ho, le⟩ := commonOpen25 s fs dense n
      obtain ⟨fin, _⟩ := actualImagesOfCommonOpen34 U ho (fun H : Subgroup G => H)
        {H | U ≤ H} (fun _ h => h)
      refine ⟨_, fin.image (fun H => H.map G.subtype), ?_⟩
      intro i v hv em en eq
      obtain ⟨H, op, hi, a, ha⟩ := spec i v hv em en eq
      exact ⟨_, ⟨H, ⟨H, le H op hi, rfl⟩, rfl⟩, a, ha⟩
    choose R hr using orbit
    refine ⟨⋃ b, R b, Set.finite_iUnion (fun b => (hr b).1), ?_⟩
    intro i v hv em en
    obtain ⟨b, hb, eq⟩ := cover i
    obtain ⟨H, hH, a, ha⟩ := (hr ⟨b,hb⟩).2 i v hv em en eq
    exact ⟨H, Set.mem_iUnion.mpr ⟨⟨b,hb⟩, hH⟩, a, ha⟩
  obtain ⟨R, fin, spec⟩ := frameChartUnion2970 A Y ρ step
  exact ⟨R, fin, fun i => spec i (points i)⟩

end Q473Plus.Cad
