import ExactJoinFirst19Complete

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact Q473.PrimeBridge

theorem member_first_intrinsic {g d : ℕ} (analytic : GeometricUniformisation)
    (i : Member g d) (faltings : TateSemisimplicity)
    (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p)
    (huryn : HurynFixedVariety) :
    ∃ q N : ℕ, 0 < q ∧ ∀ (p : ℕ) [Fact p.Prime],
      ∃ (a : ℕ → Fin (2*i.variety.dim) → ℕ) (r : Fin (2*i.variety.dim) → ℚ),
        (∀ h, Monotone (a h)) ∧ (∀ j, 0 ≤ r j) ∧
        IsGreatest {n : ℕ | ∃ W,
          stableUnder (rationalAction (actualImage analytic p i)) ⊤ W ∧
          prosolvableOn (actualImage analytic p i) W ∧ Module.finrank ℚ_[p] W = n}
          (Fintype.card {j // 0 < r j}) ∧
        ∀ h ≥ N, Nonempty (PrimaryTower i.variety p h ≃+ (∀ j, ZMod (p ^ a h j))) ∧
          ∀ j, (a (h+q) j : ℚ) - a h j = (2^q-1)*r j*2^h := by
  obtain ⟨q, N, hq, law⟩ := (member_fixed_laws analytic i faltings refs huryn).1
  refine ⟨q, N, hq, ?_⟩
  intro p inst
  obtain ⟨a, r, mono, pos, count, tailLaw⟩ := law p
  refine ⟨a, r, mono, pos, ?_, tailLaw⟩
  rw [count]
  exact (actual_greatest analytic p i).2.1

end Q473Plus
