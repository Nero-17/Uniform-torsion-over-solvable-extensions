import HilbertGlobalData

namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags

set_option maxHeartbeats 5500000

theorem HilbertGlobalData.orbitCriterion201 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertGlobalData (L := L) H u U p families r valid orbit D) :
    ∀ z t : {x : Fin n → L // Query.holds (id : K → K) valid x},
      Query.holds (id : K → K) orbit (Sum.elim z.val t.val) ↔
        H.classify _ (w.decode z) = H.classify _ (w.decode t) := by
  letI := w.ag
  letI := w.mod
  let point := fun z => H.classify _ (w.decode z)
  let embed := fun (y : markedPoints q L) =>
    w.encode _ (pullback.fst u y.val) (pullback.snd u y.val)
  have frame (z : {x : Fin n → L // Query.holds (id : K → K) valid x}) :
      ∃ a, embed (point z) a = z.val := by
    obtain ⟨a,ha⟩ := w.realize z
    obtain ⟨b,hb⟩ := (w.action (point z)).reflect a z.val ha
    exact ⟨a.trans b,hb⟩
  intro z t
  obtain ⟨a,ha⟩ := frame z
  constructor
  · intro h
    rw [← ha] at h
    obtain ⟨b,hb⟩ := (w.action (point z)).reflect a t.val h
    obtain ⟨hv,hs⟩ := w.sound (point z) (a.trans b)
    have eq : (⟨embed (point z) (a.trans b),hv⟩ :
        {x : Fin n → L // Query.holds (id : K → K) valid x}) = t := Subtype.ext hb
    exact hs.symm.trans (congrArg point eq)
  · intro h
    change point z = point t at h
    have ft : ∃ b, embed (point z) b = t.val := by
      rw [h]
      exact frame t
    obtain ⟨b,hb⟩ := ft
    rw [← ha,← hb]
    exact (w.action (point z)).action.1 a b

#print axioms HilbertGlobalData.orbitCriterion201
end Q473Plus.Effect.Payload
