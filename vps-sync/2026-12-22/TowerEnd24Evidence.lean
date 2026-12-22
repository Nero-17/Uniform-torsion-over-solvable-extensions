import TowerEnd24RunFourth
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.Payload CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.RankTables
variable {K E Z H D : Type} [Field K] [NumberField K] [Ring E] [StarRing E] [AddCommGroup D]
variable (A : AbelianVariety K) (B : BinaryProduct A A) (P : BinaryProduct B.variety B.variety)
variable (identify : E ≃+* ↥(geometricEndRing P.variety)) (p : P.variety.Points ≃+ D)
variable (dual : E → D → D) (b : Z → E) (m : Z → H → P.variety.Points)
variable (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x))
variable (N d : ℕ) (count : ℕ → ℕ → ℕ)
inductive Tower24Evidence : Prop where
| classified {k : Type} [Field k] [NumberField k]
    {Target : Scheme.{0}} {q : Target ⟶ Spec (.of k)} [NeZero N]
    (F : FineHilbertRepresentation q) {r : ℕ}
    (e : ↥(division A.Points N) ≃ (Fin r → ZMod N))
    (small : Module.finrank ℚ K ≤ d)
    (cont : ∀ x : ↥(division A.Points N),
      IsOpen {a : Field.absoluteGaloisGroup K | a • x.val = x.val})
    (classify : MetricFixedClassification P.variety N F
      (Quotient (metricGroundSetoid P.variety identify p dual
        (metricLevelStabilizer P.variety N) b m ros)))
    {Dmax : ℕ} (degree : d*((N^r)^(N^r)) ≤ Dmax)
    (Hit : ℕ → ℕ → ℕ → Prop) [∀ i j, DecidablePred (Hit i j)]
    (cost : ℕ → ℕ → ℕ → ℕ) (ex : ∀ i j, ∃ n, Hit i j n)
    (same : count = tower24_run_count Hit cost ex)
    (search : ∃ n, Hit A.dim d n ∧ (∀ j < n, ¬ Hit A.dim d j) ∧
      ∀ (M : Type) [Field M] [Algebra k M] [FiniteDimensional k M],
      Module.finrank k M ≤ Dmax →
      ∀ (V : Type) (_ : V ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k M)))),
        Finite V ∧ Nat.card V ≤ cost A.dim d n)

theorem tower24_evidence_count
    (ev : Tower24Evidence A B P identify p dual b m ros N d count) :
    Finite (Quotient (metricMarkedSetoid P.variety identify p dual b m ros)) ∧
    Nat.card (Quotient (metricMarkedSetoid P.variety identify p dual b m ros)) ≤ count A.dim d := by
  cases ev with
  | classified F e small cont classify degree Hit cost ex same search =>
    rw [same]
    exact tower24_run_fourth_class A B P identify p dual b m ros N F e small cont classify degree Hit cost ex search
#print axioms tower24_evidence_count
end Q473Plus.Effect.RankTables