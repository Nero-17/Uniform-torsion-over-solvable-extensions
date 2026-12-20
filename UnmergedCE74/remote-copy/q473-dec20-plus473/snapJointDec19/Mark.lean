import MetricGroundClasses
import HilbertFineMap

open CategoryTheory AlgebraicGeometry Q473Plus.Effect.Payload
open Q473Plus.Effect.Atlas
namespace Q473Plus.Effect.RankTables

variable {Z k L : Type} [Field k] [Field L] [Algebra k L]
    {Y : Scheme.{0}} {q : Y ⟶ Spec (.of k)}

noncomputable def metricMarkedFibreEmbedding (rel : Setoid Z)
    (F : FineHilbertRepresentation q)
    (family : Z → F.Family (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (separate : ∀ x y, family x = family y → rel.r x y) :
    Quotient rel ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k L))) where
  toFun x := family x.out
  inj' := by
    intro x y h
    have he : Quotient.mk rel x.out = Quotient.mk rel y.out :=
      Quotient.sound (separate x.out y.out h)
    simpa only [Quotient.out_eq] using he

/-- Representatives may lie on different charts. Only equality of the two
composite classifying maps needs to reflect the marked equivalence. -/
noncomputable def metricMarkedChartEmbedding (rel : Setoid Z)
    (F : FineHilbertRepresentation q)
    {I : Type} (chart : I → Scheme.{0}) (t : ∀ i, chart i ⟶ Spec (.of k))
    (universal : ∀ i, F.Family (t i)) (index : Z → I)
    (point : ∀ x, markedPoints (t (index x)) L)
    (separate : ∀ x y,
      (point x).val ≫ (F.classify _ (universal (index x))).val =
      (point y).val ≫ (F.classify _ (universal (index y))).val → rel.r x y) :
    Quotient rel ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
  refine metricMarkedFibreEmbedding rel F
    (fun x => F.fibre (universal (index x)) (point x)) ?_
  intro x y h
  apply separate x y
  rw [← F.naturality (universal (index x)) (point x),
      ← F.naturality (universal (index y)) (point y), h]

end Q473Plus.Effect.RankTables

