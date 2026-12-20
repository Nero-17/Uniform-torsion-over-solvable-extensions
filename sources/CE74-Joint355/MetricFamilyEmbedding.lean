import MetricHilbertIso
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.Payload Q473Plus.Effect.Atlas CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.RankTables
variable {K E Z H D : Type} [Field K] [Ring E] [StarRing E] [AddCommGroup D]
    (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    (p : X.Points ≃+ D) (dual : E → D → D)
    (b : Z → E) (m : Z → H → X.Points)
    (ros : ∀ f x, p ((identify (star f)).val x) = dual f (p x))

noncomputable def metric_family_embedding {k L : Type} [Field k] [Field L] [Algebra k L]
    {Y : Scheme.{0}} {q : Y ⟶ Spec (.of k)} (F : FineHilbertRepresentation q)
    {Obj : Type} (iso : Setoid Obj)
    (classes : Quotient iso ≃ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    (obj : Z → Obj)
    (forget : ∀ x y, iso.r (obj x) (obj y) →
      ∃ (φ : X.Points ≃+ X.Points) (hφ : φ.toAddMonoidHom ∈ geometricEndRing X),
        φ.symm.toAddMonoidHom ∈ geometricEndRing X ∧
        (∀ v, dual (identify.symm ⟨φ.toAddMonoidHom,hφ⟩) (p ((identify (b y)).val (φ v))) =
          p ((identify (b x)).val v)) ∧ ∀ w, φ (m x w) = m y w) :
    Quotient (metricMarkedSetoid X identify p dual b m ros) ↪
      F.Family (Spec.map (CommRingCat.ofHom (algebraMap k L))) where
  toFun z := classes (Quotient.mk iso (obj z.out))
  inj' := by
    intro x y h
    have e : iso.r (obj x.out) (obj y.out) := Quotient.exact (classes.injective h)
    have r : (metricMarkedSetoid X identify p dual b m ros).r x.out y.out :=
      (metric_geometric_iso_iff X identify p dual b m _ _).mpr (forget _ _ e)
    exact (Quotient.out_eq x).symm.trans ((Quotient.sound r).trans (Quotient.out_eq y))

#print axioms metric_family_embedding
end Q473Plus.Effect.RankTables
