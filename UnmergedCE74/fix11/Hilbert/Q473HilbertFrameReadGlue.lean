import Q473HilbertDirectOverlap

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL

variable {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}

theorem frameReadOnFibre473 {F : Type} [Field F]
    (D : HilbertReal24Frames u U F R n r orbit) (i : U.I₀)
    (x : Spec (.of F) ⟶ U.X i) :
    ∃ w : D.V (pullback u (x ≫ U.f i)) ≃ₗ[F] (Fin r → F),
      D.encode _ (pullback.fst u (x ≫ U.f i)) (pullback.snd u (x ≫ U.f i)) w =
        D.read i x := by
  obtain ⟨e,h₁,h₂⟩ := FineHilbertRepresentation.universalPull u (U.f i) x _ rfl
  refine ⟨(D.sections e).trans (D.frame i x), ?_⟩
  rw [D.invariant e, h₁, h₂] <;> rfl

theorem frameReadGlue473 {K : Type} [Field K] [IsReduced X]
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (H : FineHilbertRepresentation q) (families : ∀ i, H.Family (U.f i ≫ p))
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (valid : Query R (Fin n))
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) (H.maps U p families) valid) :
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p ∧
      ∀ (F : Type) [Field F] [IsAlgClosed F] (i : U.I₀) (x : Spec (.of F) ⟶ U.X i),
        ∃ w : (data F).V (pullback u (x ≫ U.f i)) ≃ₗ[F] (Fin r → F),
          ∃ h : Query.holds (data F).c valid
            ((data F).encode _ (pullback.fst u (x ≫ U.f i)) (pullback.snd u (x ≫ U.f i)) w),
            (classes F).point ⟨_,h⟩ = (x ≫ U.f i) ≫ g := by
  obtain ⟨_,g,⟨hg,hp⟩,uniq⟩ := hilbert_direct_overlap_glue473 p q H families data valid classes
  refine ⟨g, ⟨hg,hp,?_⟩, fun g' h => uniq g' ⟨h.1,h.2.1⟩⟩
  intro F _ _ i x
  obtain ⟨w,hw⟩ := frameReadOnFibre473 (data F) i x
  refine ⟨w, ?_⟩
  rw [hw, Category.assoc, hg i]
  exact ⟨(classes F).legal i x, (classes F).localClass i x⟩

#print axioms frameReadGlue473
end Q473Plus.Effect.Payload
