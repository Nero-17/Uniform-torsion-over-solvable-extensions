import HilbertUniversalFrames

namespace Q473Plus.Effect.Payload.HilbertReal24Frames
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

variable {X E : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {L R : Type} [Field L] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    (D : HilbertReal24Frames u U L R n r orbit)
    (p : Spec (.of L) ⟶ X)

/-- Enumerate all standard opens containing the coordinate vector. -/
noncomputable def frameCover473 [DecidableEq L] (a : LiftAt (U := U) p)
    (v : D.V (pullback u p)) : Finset (Fin r) :=
  Finset.univ.filter fun j => D.liftedFrame p a v j ≠ 0

theorem frameCover473_spec [DecidableEq L] (a : LiftAt (U := U) p)
    (v : D.V (pullback u p)) :
    (D.frameCover473 p a v).Nonempty ↔ v ≠ 0 := by
  constructor
  · rintro ⟨j,hj⟩ rfl
    exact (Finset.mem_filter.mp hj).2 (by simp)
  · intro hv
    by_contra he
    apply hv
    apply (D.liftedFrame p a).injective
    rw [map_zero]
    funext j
    by_contra hj
    exact he ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩

theorem frameCover473_rebase [DecidableEq L] (a b : LiftAt (U := U) p)
    (v : D.V (pullback u p)) (hv : v ≠ 0) :
    ∃ j ∈ D.frameCover473 p b v,
      let w := D.transitionAt p a b (D.liftedFrame p a v)
      (w j)⁻¹ * w j = 1 := by
  obtain ⟨j,hj⟩ := (D.frameCover473_spec p b v).mpr hv
  refine ⟨j,hj,?_⟩
  have hj' : D.liftedFrame p b v j ≠ 0 := (Finset.mem_filter.mp hj).2
  simpa [transitionAt] using inv_mul_cancel₀ hj'

end Q473Plus.Effect.Payload.HilbertReal24Frames
