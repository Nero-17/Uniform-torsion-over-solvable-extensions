import Q473HilbertFrameResidue

namespace Q473Plus.Effect.Payload.HilbertReal24Frames
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

/-- The same regular coordinates give the principal opens and the finite
fibre search. The residue fields may vary with the point. -/
theorem frameResidueCover473 {X E S : Scheme.{0}} {u : E ⟶ X}
    {U : X.OpenCover.{0}} {R : Type} {n r : ℕ}
    {orbit : Query R (Fin n ⊕ Fin n)}
    (L : S → Type) [∀ x, Field (L x)] [∀ x, DecidableEq (L x)]
    (D : ∀ x, HilbertReal24Frames u U (L x) R n r orbit)
    (p : ∀ x, Spec (.of (L x)) ⟶ X)
    (a : ∀ x, LiftAt (U := U) (p x))
    (s : Fin r → Γ(S, ⊤))
    (ι : ∀ x : S, IsLocalRing.ResidueField (S.presheaf.stalk x) →+* L x)
    (nonzero : ∀ x : S, ∃ j : Fin r,
      IsLocalRing.residue _ (S.presheaf.germ ⊤ x (by trivial) (s j)) ≠ 0) :
    let v := fun x : S => ((D x).liftedFrame (p x) (a x)).symm
      (fun j => ι x (IsLocalRing.residue _ (S.presheaf.germ ⊤ x (by trivial) (s j))))
    (⨆ j, S.basicOpen (s j)) = ⊤ ∧
    ∃ W : S.OpenCover.{0}, ∀ i, ∃ j : Fin r,
      W.X i = (S.basicOpen (s j)).toScheme ∧
      ∀ x : S, x ∈ S.basicOpen (s j) ↔
        j ∈ (D x).frameCover473 (p x) (a x) (v x) := by
  intro v
  have spec := fun x : S => frameResidueSearch473 x (W := ⊤) (by trivial) s
    (ι x) (D x) (p x) (a x)
  have hv : ∀ x : S, v x ≠ 0 := by
    intro x
    apply (spec x).2.mp
    obtain ⟨j, hj⟩ := nonzero x
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨j, (frameResidue473 (s j) x (by trivial)).mpr hj⟩
  apply framePrincipalOpens473 L D p a v hv s
  intro x j
  refine ((spec x).1 j).trans ?_
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩
end Q473Plus.Effect.Payload.HilbertReal24Frames
