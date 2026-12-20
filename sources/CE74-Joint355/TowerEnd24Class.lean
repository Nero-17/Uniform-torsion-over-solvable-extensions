import MetricClassBoundDegree
import MetricActualGroundDegree
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.Payload CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.RankTables
variable {K E Z H D k : Type} [Field K] [NumberField K] [Ring E] [StarRing E]
  [AddCommGroup D] [Field k] [NumberField k]
  {Target : Scheme.{0}} {q : Target ⟶ Spec (.of k)}

theorem tower24_class_from_hilbert (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    (p : X.Points ≃+ D) (dual : E → D → D)
    (b : Z → E) (m : Z → H → X.Points)
    (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x))
    (N : ℕ) [NeZero N] (F : FineHilbertRepresentation q) {d r : ℕ}
    (e : ↥(division X.Points N) ≃ (Fin r → ZMod N)) (small : Module.finrank ℚ K ≤ d)
    (cont : ∀ x : ↥(division X.Points N),
      IsOpen {a : Field.absoluteGaloisGroup K | a • x.val = x.val})
    (classify : MetricFixedClassification X N F
      (Quotient (metricGroundSetoid X identify p dual (metricLevelStabilizer X N) b m ros)))
    {Dmax : ℕ} (degree : d*((N^r)^(N^r)) ≤ Dmax)
    (Hit : ℕ → Prop) (cost : ℕ → ℕ)
    (search : ∃ n, Hit n ∧ (∀ j < n, ¬ Hit j) ∧
      ∀ (M : Type) [Field M] [Algebra k M] [FiniteDimensional k M],
      Module.finrank k M ≤ Dmax →
      ∀ (V : Type) (_ : V ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k M)))),
        Finite V ∧ Nat.card V ≤ cost n)
    (g : ℕ) (count : ℕ → ℕ → ℕ)
    (budget : ∀ n, Hit n → (∀ j < n, ¬ Hit j) → cost n ≤ count g d) :
    Finite (Quotient (metricMarkedSetoid X identify p dual b m ros)) ∧
    Nat.card (Quotient (metricMarkedSetoid X identify p dual b m ros)) ≤ count g d := by
  obtain ⟨t, hit, first, uniformly⟩ := search
  refine metric_actual_ground_degree X identify p dual b m ros N F e small cont classify ?_
  intro M _ _ _ hM V embedding
  obtain ⟨finiteV, size⟩ := uniformly M (hM.trans degree) V embedding
  exact ⟨finiteV, size.trans (budget t hit first)⟩

#print axioms tower24_class_from_hilbert
end Q473Plus.Effect.RankTables
