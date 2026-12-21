import HilbertMarkedGeometry
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes

open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
set_option maxHeartbeats 7500000

open GeometricFamily.Ranked.ChildTags
open Q473Plus.HilbertConeGraph
def orderedMarkCheck473 {m : ℕ} {C T : Type} [DecidableEq C] [DecidableEq T]
    (left right : Fin m → C) (pairing expected : Fin m → Fin m → T) : Bool :=
  decide (∀ i, left i = right i ∧ ∀ j, pairing i j = expected i j)

theorem orderedMarkCheck473_spec {m : ℕ} {C T : Type} [DecidableEq C] [DecidableEq T]
    (left right : Fin m → C) (pairing expected : Fin m → Fin m → T) :
    orderedMarkCheck473 left right pairing expected = true ↔
      (∀ i, left i = right i) ∧ ∀ i j, pairing i j = expected i j := by
  unfold orderedMarkCheck473
  rw [decide_eq_true_eq]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
    fun h i => ⟨h.1 i, h.2 i⟩⟩

theorem HilbertMarkedGeometry.orderedReadback473 {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertMarkedGeometry (L := L) H u U p families r valid orbit D)
    (y z : markedPoints q L) (e : (Fin r → L) ≃ₗ[L] (Fin r → L))
    {m : ℕ} (labels : Fin m ≃ w.M)
    {C T : Type} [DecidableEq C] [DecidableEq T]
    (encode : w.A z → C) (faithful : Function.Injective encode)
    (pairing : w.A z → w.A z → T) (expected : Fin m → Fin m → T) :
    letI := w.ag
    hilbertPush (fun v => e v) (family L (w.coords y) (w.mark y)) =
      family L (w.coords z) (w.mark z) →
    ∃ f : w.A y ≃+ w.A z, y = z ∧ (∀ k, f (w.mark y k) = w.mark z k) ∧
      (orderedMarkCheck473 (fun i => encode (f (w.mark y (labels i))))
        (fun i => encode (w.mark z (labels i)))
        (fun i j => pairing (f (w.mark y (labels i))) (f (w.mark y (labels j)))) expected = true ↔
        (∀ k, f (w.mark y k) = w.mark z k) ∧
          ∀ i j, pairing (w.mark z (labels i)) (w.mark z (labels j)) = expected i j) := by
  letI := w.ag
  intro h
  obtain ⟨f,hf,hm⟩ := reconstruct (w.coords y) (w.coords z) e (w.mark y) (w.mark z)
    (w.nonzero y) (w.separates y) (w.separates z) h
  refine ⟨f, w.fine y z e f hf hm, hm, ?_⟩
  rw [orderedMarkCheck473_spec]
  constructor
  · rintro ⟨codes, pairs⟩
    constructor
    · intro k
      obtain ⟨i, rfl⟩ := labels.surjective k
      exact faithful (codes i)
    · intro i j
      simpa only [hm] using pairs i j
  · rintro ⟨marks, pairs⟩
    exact ⟨fun i => congrArg encode (marks _), fun i j => by
      simpa only [marks] using pairs i j⟩

#print axioms HilbertMarkedGeometry.orderedReadback473
end Q473Plus.Effect.Payload
