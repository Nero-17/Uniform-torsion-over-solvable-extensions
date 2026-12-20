import MetricActualGroundDegree
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.Payload CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.RankTables
variable {K E Z H D k : Type} [Field K] [NumberField K] [Ring E] [StarRing E]
  [AddCommGroup D] [Field k] [NumberField k]
  {Target : Scheme.{0}} {q : Target ⟶ Spec (.of k)}

theorem metric_restrict_classification (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    (p : X.Points ≃+ D) (dual : E → D → D)
    (b : Z → E) (m : Z → H → X.Points)
    (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x))
    (N : ℕ) (F : FineHilbertRepresentation q)
    (source : ∀ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L →
      L.fixingSubgroup = (metricLevelStabilizer X N :
        Subgroup (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) →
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
          ∀ w, f.val (m x w) = m y w) :
    MetricFixedClassification X N F
      (Quotient (metricGroundSetoid X identify p dual (metricLevelStabilizer X N) b m ros)) := by
  intro L fin eq
  obtain ⟨alg,Obj,iso,obj,⟨family⟩,realize⟩ := source L fin eq
  letI : Algebra k ↥L := alg
  let rel := metricGroundSetoid X identify p dual (metricLevelStabilizer X N) b m ros
  have reflect : ∀ x y, iso.r (obj x) (obj y) → rel.r x y := by
    intro x y h
    obtain ⟨f,g,gf,fg,hg,hp,hm⟩ := realize x y h
    let u : Eˣ := ⟨identify.symm f,identify.symm g,
      by rw [← map_mul,fg,map_one],by rw [← map_mul,gf,map_one]⟩
    have hu : identify (u:E) = f := identify.apply_symm_apply f
    refine ⟨u,?_,?_,?_⟩
    · intro a v
      rw [hu]
      exact hg a.val (by rw [eq]; exact a.property) v
    · intro v
      rw [hu]
      exact hp v
    · intro w
      rw [hu]
      exact hm w
  refine ⟨alg,⟨⟨fun z => family (Quotient.mk iso (obj z.out)),?_⟩⟩⟩
  intro x y h
  have he : iso.r (obj x.out) (obj y.out) := Quotient.exact (family.injective h)
  exact (Quotient.out_eq x).symm.trans
    ((Quotient.sound (reflect _ _ he)).trans (Quotient.out_eq y))
#print axioms metric_restrict_classification
end Q473Plus.Effect.RankTables
