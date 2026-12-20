import MetricGroundClasses
import MetricFixedClassCount
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.Payload CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.RankTables
variable {K E Z H D k : Type} [Field K] [NumberField K] [Ring E] [StarRing E]
  [AddCommGroup D] [Field k] [NumberField k]
  {Target : Scheme.{0}} {q : Target ⟶ Spec (.of k)}

theorem metric_actual_ground_degree (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    (p : X.Points ≃+ D) (dual : E → D → D)
    (b : Z → E) (m : Z → H → X.Points)
    (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x))
    (N : ℕ) [NeZero N] (F : FineHilbertRepresentation q) {d r C : ℕ}
    (e : ↥(division X.Points N) ≃ (Fin r → ZMod N)) (small : Module.finrank ℚ K ≤ d)
    (cont : ∀ x : ↥(division X.Points N),
      IsOpen {a : Field.absoluteGaloisGroup K | a • x.val = x.val})
    (classify : MetricFixedClassification X N F
      (Quotient (metricGroundSetoid X identify p dual (metricLevelStabilizer X N) b m ros)))
    (bound : ∀ (M : Type) [Field M] [Algebra k M] [FiniteDimensional k M],
      Module.finrank k M ≤ d*((N^r)^(N^r)) →
      ∀ (V : Type) (_ : V ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k M)))),
        Finite V ∧ Nat.card V ≤ C) :
    Finite (Quotient (metricMarkedSetoid X identify p dual b m ros)) ∧
    Nat.card (Quotient (metricMarkedSetoid X identify p dual b m ros)) ≤ C := by
  obtain ⟨hf,hc⟩ := metric_fixed_class_count X N F _ e small cont classify bound
  letI := hf
  let j := metric_forget_embedding X identify p dual b m (metricLevelStabilizer X N) ros
  exact ⟨Finite.of_injective j j.injective,(Nat.card_le_card_of_injective j j.injective).trans hc⟩

#print axioms metric_actual_ground_degree
end Q473Plus.Effect.RankTables
