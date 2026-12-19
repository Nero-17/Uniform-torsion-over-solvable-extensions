import Q473Plus.Effect.FrameCoordinates
namespace Q473Plus.Effect.Atlas.Query
open RankTables Matrix MvPolynomial
variable {R k Ω W : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [AddCommGroup W] [Module Ω W] {r t p l : ℕ}

theorem cone_change (c : R → k) (one : R) (a : Fin l → Formula (R ⊕ Fin p) (Fin t × Fin r))
    (e : (W ≃ₗ[Ω] (Fin r → Ω)) → Fin p → Ω) (S : Set (Fin t → W))
    (points : ∀ f z, holds c (coneQuery one a) (Sum.elim (e f) z) ↔ inFrame f z ∈ S)
    (f : W ≃ₗ[Ω] (Fin r → Ω)) (M : (Matrix (Fin r) (Fin r) Ω)ˣ) (z : Fin t × Fin r → Ω) :
    holds c (coneQuery one a) (Sum.elim (e f) z) ↔
      actTuple M.val z ∈ zeroLocus Ω (coneIdeal c a (e (f.trans (frameEquiv M)))) := by
  rw [← coneQuery_spec c one, points, points, inFrame_change]

theorem slot_change (e : (W ≃ₗ[Ω] (Fin r → Ω)) → Fin p → Ω) (slot : Fin r → Fin p)
    (v : W) (hv : v ≠ 0)
    (coord : ∀ f, e f ∘ slot = normalizeProjective (f v) (by simp [hv]))
    (f : W ≃ₗ[Ω] (Fin r → Ω)) (M : (Matrix (Fin r) (Fin r) Ω)ˣ) :
    ∃ h : M.val.mulVec (e f ∘ slot) ≠ 0,
      e (f.trans (frameEquiv M)) ∘ slot = normalizeProjective (M.val.mulVec (e f ∘ slot)) h := by
  rw [coord,coord]
  exact mark_change f M v hv
end Q473Plus.Effect.Atlas.Query
