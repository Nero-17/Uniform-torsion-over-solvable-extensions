import MetricCoordinateClassCount
import HilbertAllMarks
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.Payload CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.RankTables
variable {K E Z D k : Type} [Field K] [NumberField K] [Ring E] [StarRing E]
  [AddCommGroup D] [Field k] [NumberField k]
  {Target : Scheme.{0}} {q : Target ⟶ Spec (.of k)}

theorem metric_coordinate_basis_count (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    (p : X.Points ≃+ D) (dual : E → D → D)
    {N r : ℕ} [NeZero N] (b : Z → E) (marks : Z → ((Fin r → ZMod N) ≃+ ↥(division X.Points N)))
    (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x))
    (F : FineHilbertRepresentation q)
    {I : Type} [Finite I] {d C : ℕ}
    (coord : X.Points → I → AlgebraicClosure K) (inj : Function.Injective coord)
    (nat : ∀ (a : Field.absoluteGaloisGroup K) x i,
      coord (a • x) i = (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from a) (coord x i))
    (e : X.Points → X.Points → AlgebraicClosure K)
    (weil : ∀ (a : Field.absoluteGaloisGroup K) (x y : ↥(division X.Points N)),
      e (a • x.val) (a • y.val) =
        (show AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K from a) (e x.val y.val))
    (x y : ↥(division X.Points N)) (hz : IsPrimitiveRoot (e x.val y.val) N)
    (coords : ↥(division X.Points N) ≃ (Fin r → ZMod N)) (small : Module.finrank ℚ K ≤ d)
    (source : ∀ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L →
      L.fixingSubgroup = (metricLevelStabilizer X N :
        Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) →
      (∀ v : ↥(division X.Points N), ∀ i, coord v.val i ∈ L) →
      ∀ z : L, IsPrimitiveRoot z N → z.val = e x.val y.val →
      ∃ alg : Algebra k ↥L, letI : Algebra k ↥L := alg
      ∃ (Obj : Type) (iso : Setoid Obj) (obj : Z → Obj),
      Nonempty (Quotient iso ≃ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k ↥L)))) ∧
      ∀ x y, iso.r (obj x) (obj y) →
        ∃ f g : ↥(geometricEndRing X), g*f = 1 ∧ f*g = 1 ∧
          (∀ a ∈ L.fixingSubgroup, ∀ v : X.Points,
            f.val ((show Field.absoluteGaloisGroup K from a) • v) =
              (show Field.absoluteGaloisGroup K from a) • f.val v) ∧
          (∀ v, dual (identify.symm f) (p ((identify (b y)).val (f.val v))) =
            p ((identify (b x)).val v)) ∧
          ∀ i, f.val (marks x (Pi.single i 1)).val = (marks y (Pi.single i 1)).val) 
    (bound : ∀ (M : Type) [Field M] [Algebra k M] [FiniteDimensional k M],
      Module.finrank k M ≤ d*((N^r)^(N^r)) →
      ∀ (V : Type) (_ : V ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k M)))),
        Finite V ∧ Nat.card V ≤ C) :
    Finite (Quotient (metricMarkedSetoid X identify p dual b (fun z w => (marks z w).val) ros)) ∧
    Nat.card (Quotient (metricMarkedSetoid X identify p dual b (fun z w => (marks z w).val) ros)) ≤ C := by
  refine metric_actual_ground_degree X identify p dual b (fun z w => (marks z w).val) ros N F coords small
    (fun v => metric_coord_open X coord nat inj v.val) ?_ bound
  apply metric_restrict_classification
  intro L fin eq
  obtain ⟨z,primitive,matchRoot⟩ := metric_pair_root X N L eq e weil x y hz
  obtain ⟨alg,Obj,iso,obj,classes,reflect⟩ :=
    source L fin eq (metric_coord_level X N coord nat L eq) z primitive matchRoot
  refine ⟨alg,Obj,iso,obj,classes,?_⟩
  intro i j related
  obtain ⟨f,g,gf,fg,ge,polar,h⟩ := reflect i j related
  exact ⟨f,g,gf,fg,ge,polar,hilbert_division_marks (marks i) (marks j) f.val h⟩
#print axioms metric_coordinate_basis_count
end Q473Plus.Effect.RankTables

