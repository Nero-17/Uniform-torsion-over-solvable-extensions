import Q473HilbertFrameCover

namespace Q473Plus.Effect.Payload.HilbertReal24Frames
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

/-- The same regular coordinates give the principal opens and the finite
fibre search. The residue fields may vary with the point. -/
theorem framePrincipalOpens473 {X E S : Scheme.{0}} {u : E ⟶ X}
    {U : X.OpenCover.{0}} {R : Type} {n r : ℕ}
    {orbit : Query R (Fin n ⊕ Fin n)}
    (L : S → Type) [∀ x, Field (L x)] [∀ x, DecidableEq (L x)]
    (D : ∀ x, HilbertReal24Frames u U (L x) R n r orbit)
    (p : ∀ x, Spec (.of (L x)) ⟶ X)
    (a : ∀ x, LiftAt (U := U) (p x))
    (v : ∀ x, (D x).V (pullback u (p x))) (hv : ∀ x, v x ≠ 0)
    (s : Fin r → Γ(S, ⊤))
    (regular : ∀ (x : S) j, x ∈ S.basicOpen (s j) ↔
      (D x).liftedFrame (p x) (a x) (v x) j ≠ 0) :
    (⨆ j, S.basicOpen (s j)) = ⊤ ∧
    ∃ W : S.OpenCover.{0}, ∀ i, ∃ j : Fin r,
      W.X i = (S.basicOpen (s j)).toScheme ∧
      ∀ x : S, x ∈ S.basicOpen (s j) ↔
        j ∈ (D x).frameCover473 (p x) (a x) (v x) := by
  have cover : (⨆ j, S.basicOpen (s j)) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨j,hj⟩ := ((D x).frameCover473_spec (p x) (a x) (v x)).mpr (hv x)
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨j, (regular x j).mpr (Finset.mem_filter.mp hj).2⟩
  refine ⟨cover, S.openCoverOfIsOpenCover (fun j => S.basicOpen (s j)) cover, ?_⟩
  intro i
  change Fin r at i
  refine ⟨i, rfl, ?_⟩
  intro x
  refine (regular x i).trans ?_
  constructor
  · intro h
    exact Finset.mem_filter.mpr ⟨@Finset.mem_univ (Fin r) inferInstance i, h⟩
  · intro h
    exact (Finset.mem_filter.mp h).2

end Q473Plus.Effect.Payload.HilbertReal24Frames
