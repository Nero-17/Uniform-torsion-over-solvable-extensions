import Q473Plus.Effect.OpenPiece
import Q473Plus.Effect.ClosedPiece
import Q473Plus.Effect.RelativeSmooth

namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (F : GeometricFamily K)

theorem splitSourceSamples (U : F.X.Opens) {k : ℕ} (hk : F.occurs k) :
    ∃ p q : ℕ, p + q = k ∧ (F.openPiece U).occurs p ∧
      (F.closedPiece ⟨(U : Set F.X)ᶜ,U.isOpen.isClosed_compl⟩).occurs q := by
  classical
  obtain ⟨b,hb,⟨e⟩⟩ := hk
  let S := Finset.univ.filter (fun i : Fin k => (e i).val (IsLocalRing.closedPoint K) ∈ U)
  refine ⟨S.card,Sᶜ.card,?_,F.sample_openPiece U hb e S ?_,
    F.sample_closedPiece _ hb e Sᶜ ?_⟩
  · simpa using Finset.card_add_card_compl S
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i hi inside
    exact Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,inside⟩)

theorem smoothSplit [CharZero K] [IsIntegral F.X] [IsIntegral F.B]
    [IsDominant F.π] [LocallyOfFinitePresentation F.π] :
    ∃ U : F.X.Opens, Dense (U : Set F.X) ∧ Smooth (F.openPiece U).π ∧
      ∀ k, F.occurs k → ∃ p q : ℕ, p + q = k ∧ (F.openPiece U).occurs p ∧
        (F.closedPiece ⟨(U : Set F.X)ᶜ,U.isOpen.isClosed_compl⟩).occurs q := by
  obtain ⟨dense,sm⟩ := denseSmoothRestriction F.π F.t
  exact ⟨F.π.smoothLocus,dense,sm,fun _ hk => F.splitSourceSamples _ hk⟩
#print axioms smoothSplit
end Q473Plus.Effect.Payload.GeometricFamily

