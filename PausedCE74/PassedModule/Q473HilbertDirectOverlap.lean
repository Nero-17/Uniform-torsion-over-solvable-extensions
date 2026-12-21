import ClassBijective
import HilbertFineMap

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas

theorem hilbert_direct_overlap_glue473
    {X E Y : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}}
    {R : Type} {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {K : Type} [Field K] [IsReduced X]
    (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K)) [IsSeparated q]
    (H : FineHilbertRepresentation q)
    (families : ∀ i, H.Family (U.f i ≫ p))
    (data : ∀ (F : Type) [Field F] [IsAlgClosed F], HilbertReal24Frames u U F R n r orbit)
    (valid : Query R (Fin n))
    (classes : ∀ (F : Type) [Field F] [IsAlgClosed F],
      HilbertReal24ClassOrbit (data F) (H.maps U p families) valid) :
    (∀ i j, pullback.fst (U.f i) (U.f j) ≫ H.maps U p families i =
      pullback.snd (U.f i) (U.f j) ≫ H.maps U p families j) ∧
    ∃! g : X ⟶ Y, (∀ i, U.f i ≫ g = H.maps U p families i) ∧ g ≫ q = p := by
  let f := H.maps U p families
  have base : ∀ i, f i ≫ q = U.f i ≫ p := H.maps_base U p families
  have compat : ∀ i j, pullback.fst (U.f i) (U.f j) ≫ f i =
      pullback.snd (U.f i) (U.f j) ≫ f j := by
    intro i j
    letI := hilbert_overlap_reduced U i j
    refine hilbertPointEquality q _ _ ?_ ?_
    · rw [Category.assoc, Category.assoc, base, base, ← Category.assoc,
        pullback.condition, Category.assoc]
    · intro F _ _ z
      rw [← Category.assoc, ← Category.assoc]
      let D := data F
      let C := classes F
      let x := z ≫ pullback.fst (U.f i) (U.f j)
      let y := z ≫ pullback.snd (U.f i) (U.f j)
      letI := D.add
      letI := D.modL
      have same : x ≫ U.f i = y ≫ U.f j := by
        unfold x y
        rw [Category.assoc, Category.assoc, pullback.condition]
      have conj : Query.holds D.c orbit (Sum.elim (D.read i x) (D.read j y)) :=
        hilbert_real24_transition u U D.c orbit D.V D.sections D.encode
          D.invariant D.act i j x y same (D.frame i x) (D.frame j y)
      exact (C.localClass i x).symm.trans
        ((C.reflectPoint ⟨_, C.legal i x⟩ ⟨_, C.legal j y⟩ conj).trans (C.localClass j y))
  exact ⟨compat, hilbert_glue_over U p q f compat base⟩

#print axioms hilbert_direct_overlap_glue473
end Q473Plus.Effect.Payload
