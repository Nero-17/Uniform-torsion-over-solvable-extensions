import HilbertFieldStable
import HilbertUniversalFrames
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags
attribute [local instance] HilbertReal24Frames.add HilbertReal24Frames.modL
theorem hilbertReadStable473 {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Encodable K] [DecidableEq K] [Field L] [IsAlgClosed L] [Algebra K L]
    {Y E : Scheme.{0}} {u : E ⟶ Y} {W : Y.OpenCover.{0}}
    (α : K) (field : Coeff) (rep : Payload.Represents field α)
    {n r : ℕ} (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (F : HilbertReal24Frames u W L K n r orbit)
    (D : PresentationCode K n)
    (ok : Query.checkOrbit (fieldDecision decideAtlas α field rep) 1 valid orbit D = true)
    (compatible : ∀ x z : Fin n → L, Query.holds F.c orbit (Sum.elim x z) →
      Query.holds (id : K → K) orbit (Sum.elim x z))
    (y : Spec (.of L) ⟶ Y) (x : Fin D.1 → L)
    (a b : HilbertReal24Frames.LiftAt (U := W) y)
    (ha : Joint.relation D.2.2.2 (id : K → K) (F.read a.1 a.2.val) x) :
    Joint.relation D.2.2.2 (id : K → K) (F.read b.1 b.2.val) x := by
  obtain ⟨s, hs⟩ := F.liftFrameExists y a
  obtain ⟨t, ht⟩ := F.liftFrameExists y b
  have h := (F.act y).action.1 s t
  rw [hs, ht] at h
  exact hilbertFieldStable α field rep valid orbit D ok x _ _ ha (compatible _ _ h)
end Q473Plus.Effect.Payload
