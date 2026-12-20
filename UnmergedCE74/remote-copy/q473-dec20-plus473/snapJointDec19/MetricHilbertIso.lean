import MetricMarkedQuotient
import HilbertFineMap
open Q473.Main Q473.ModelBridge Q473.DepthBridge Q473.PrimeBridge Q473.Variety
open Q473Plus.Effect.Payload Q473Plus.Effect.Atlas CategoryTheory AlgebraicGeometry
namespace Q473Plus.Effect.RankTables
variable {K E Z H D : Type} [Field K] [Ring E] [StarRing E] [AddCommGroup D]
    (X : AbelianVariety K) (identify : E ≃+* ↥(geometricEndRing X))
    (p : X.Points ≃+ D) (dual : E → D → D)
    (b : Z → E) (m : Z → H → X.Points)

theorem metric_geometric_iso_iff (x y : Z) :
    metricMarkedIso X identify p dual b m x y ↔
      ∃ (φ : X.Points ≃+ X.Points) (hφ : φ.toAddMonoidHom ∈ geometricEndRing X),
        φ.symm.toAddMonoidHom ∈ geometricEndRing X ∧
        (∀ v, dual (identify.symm ⟨φ.toAddMonoidHom,hφ⟩) (p ((identify (b y)).val (φ v))) =
          p ((identify (b x)).val v)) ∧ ∀ w, φ (m x w) = m y w := by
  constructor
  · rintro ⟨g,hg,hm⟩
    let φ : X.Points ≃+ X.Points := {
      toFun := (identify (g:E)).val
      invFun := (identify (↑(g⁻¹):E)).val
      left_inv := by
        intro v
        change (identify (↑(g⁻¹):E) * identify (g:E)).val v = v
        rw [← map_mul,Units.inv_mul,map_one]
        rfl
      right_inv := by
        intro v
        change (identify (g:E) * identify (↑(g⁻¹):E)).val v = v
        rw [← map_mul,Units.mul_inv,map_one]
        rfl
      map_add' := map_add (identify (g:E)).val }
    refine ⟨φ,(identify (g:E)).property,(identify (↑(g⁻¹):E)).property,?_,hm⟩
    intro v
    change dual (identify.symm (identify (g:E))) _ = _
    rw [identify.symm_apply_apply]
    exact hg v
  · rintro ⟨φ,hφ,hi,polar,marked⟩
    obtain ⟨g,hg⟩ := metric_unit_of_geometric X identify φ hφ hi
    refine ⟨g,?_,?_⟩
    · intro v
      have hu : identify.symm ⟨φ.toAddMonoidHom,hφ⟩ = (g:E) :=
        (congrArg identify.symm hg.symm).trans (identify.symm_apply_apply _)
      rw [hu] at polar
      rw [hg]
      exact polar v
    · intro w
      rw [hg]
      exact marked w

noncomputable def metric_hilbert_points {k L : Type} [Field k] [Field L] [Algebra k L]
    {Y : Scheme.{0}} {q : Y ⟶ Spec (.of k)} (F : FineHilbertRepresentation q)
    (rel : Setoid Z)
    (realize : Quotient rel ↪ F.Family (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :
    Quotient rel ↪ markedPoints q L :=
  realize.trans (F.classify _).toEmbedding

#print axioms metric_geometric_iso_iff
end Q473Plus.Effect.RankTables
