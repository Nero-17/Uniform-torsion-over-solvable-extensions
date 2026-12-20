import TowerEnd24Stabilizer
import TowerEnd24Executable
import TowerEnd24Class
import MetricClassBoundDegree
import MetricActualGroundDegree
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.Payload CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.RankTables
variable {K E Z H D k : Type} [Field K] [NumberField K] [Ring E] [StarRing E]
  [AddCommGroup D] [Field k] [NumberField k]
  {Target : Scheme.{0}} {q : Target ⟶ Spec (.of k)}

theorem tower24_run_fourth_class (A : AbelianVariety K) (B : BinaryProduct A A)
    (P : BinaryProduct B.variety B.variety) (identify : E ≃+* ↥(geometricEndRing P.variety))
    (p : P.variety.Points ≃+ D) (dual : E → D → D)
    (b : Z → E) (m : Z → H → P.variety.Points)
    (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x))
    (N : ℕ) [NeZero N] (F : FineHilbertRepresentation q) {d r : ℕ}
    (e : ↥(division A.Points N) ≃ (Fin r → ZMod N)) (small : Module.finrank ℚ K ≤ d)
    (cont : ∀ x : ↥(division A.Points N),
      IsOpen {a : Field.absoluteGaloisGroup K | a • x.val = x.val})
    (classify : MetricFixedClassification P.variety N F
      (Quotient (metricGroundSetoid P.variety identify p dual (metricLevelStabilizer P.variety N) b m ros)))
    {Dmax : ℕ} (degree : d*((N^r)^(N^r)) ≤ Dmax)
    (Hit : ℕ → ℕ → ℕ → Prop) [∀ m d, DecidablePred (Hit m d)]
    (cost : ℕ → ℕ → ℕ → ℕ) (existsHit : ∀ m d, ∃ n, Hit m d n)
    (search : ∃ n, Hit A.dim d n ∧ (∀ j < n, ¬ Hit A.dim d j) ∧
      ∀ (M : Type) [Field M] [Algebra k M] [FiniteDimensional k M],
      Module.finrank k M ≤ Dmax →
      ∀ (V : Type) (_ : V ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k M)))),
        Finite V ∧ Nat.card V ≤ cost A.dim d n) :
    Finite (Quotient (metricMarkedSetoid P.variety identify p dual b m ros)) ∧
    Nat.card (Quotient (metricMarkedSetoid P.variety identify p dual b m ros)) ≤
      tower24_run_count Hit cost existsHit A.dim d := by
  obtain ⟨n, hit, least, bound⟩ := search
  let W := Quotient (metricGroundSetoid P.variety identify p dual (metricLevelStabilizer P.variety N) b m ros)
  have cl : MetricFixedClassification A N F W := by
    intro L fin eq
    apply classify L fin
    rw [tower24_fourth_stabilizer B P]
    exact eq
  have fixed : Finite W ∧ Nat.card W ≤ cost A.dim d n :=
    metric_fixed_class_count A N F W e small cont cl
      (fun M _ _ _ hM => bound M (hM.trans degree))
  letI : Finite W := fixed.1
  let j := metric_forget_embedding P.variety identify p dual b m
    (metricLevelStabilizer P.variety N) ros
  have le : Nat.card (Quotient (metricMarkedSetoid P.variety identify p dual b m ros)) ≤ Nat.card W :=
    Nat.card_le_card_of_injective j j.injective
  exact ⟨Finite.of_injective j j.injective, le.trans (fixed.2.trans
    (tower24_run_budget Hit cost existsHit A.dim d n hit least))⟩

#print axioms tower24_run_fourth_class
end Q473Plus.Effect.RankTables
