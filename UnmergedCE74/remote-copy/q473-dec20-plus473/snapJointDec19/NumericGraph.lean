import NumericTransition
import NumericProjPoint
import Q473Plus.Effect.RechartBase
import Q473Plus.Effect.FieldPoints
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
variable {K R Ω I : Type} [Field K] [NumberField K] [DecidableEq K] [Encodable K]
  [CommRing R] [Algebra K R] [DecidableEq R] [Field Ω] [Algebra K Ω] {n : ℕ} [Fintype I]
  {machine : Nat.Partrec.Code} {solver : Input × ℤ →. Cut} (r : ChartReceipt K R machine solver)
  {T : Scheme.{0}} [IsIntegral T] (t : T ⟶ Spec (CommRingCat.of K))
  (g : T ⟶ projective I) [IsClosedImmersion (prod.lift t g)] (e : Fin n ≃ I)
  (u : Spec (CommRingCat.of R) ⟶ T) [IsOpenImmersion u]

def NumericGraph (Ω : Type) [Field Ω] [Algebra K Ω] (i : live g)
    (edge : Query K (Fin r.arity ⊕ Fin n)) : Prop :=
  letI := (baseRing t (projectiveOpen g i)).toAlgebra
  ∀ (v : R →ₐ[K] Ω) (w : Γ(T,projectiveOpen g i) →ₐ[K] Ω),
    Atlas.Query.holds id edge (Sum.elim (fun k => v (r.x k)) (fun k => w (allRatio g (e k) i))) ↔
    chartPoint u v = chartPoint (projective_affine g t i).fromSpec w

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
theorem numericGraph_transition (E : Fin n → List (Formula K (Fin n))) (rel : allPatchRelations t g e E)
    (base : u ≫ t = Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (i : live g) (edge : Query K (Fin r.arity ⊕ Fin n))
    (ok : NumericGraph r t g e u Ω i edge) : NumericTransition r t g e u Ω i edge := by
  letI := (baseRing t (projectiveOpen g i)).toAlgebra
  let av := projective_affine g t i
  have hb : av.fromSpec ≫ t =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(T,projectiveOpen g i))) := by
    have h := rechart_base av (RingEquiv.refl _) t (fun _ => rfl)
    change (Spec.map (𝟙 _) ≫ av.fromSpec) ≫ t = _ at h
    rw [Spec.map_id,Category.id_comp] at h
    exact h
  intro y x eq
  obtain ⟨w,hw,hx⟩ := numericProjPoint t g e E rel i y x eq
  have hy : (fun k => w (allRatio g (e k) i)) = y := funext hw
  have he : chartPoint av.fromSpec w (IsLocalRing.closedPoint Ω) = av.fromSpec x :=
    congrArg (fun z => av.fromSpec z) hx
  constructor
  · intro z hz hl
    obtain ⟨v,hv⟩ := (patch_points r.x r.full r.eqs r.rel z).mp
      ((GeometricFamily.Ranked.ChildTags.patchBase_spec _ _).mp hl)
    have h : chartPoint u v = chartPoint av.fromSpec w :=
      (ok v w).mp (by rw [hy,show (fun k => v (r.x k)) = z from funext hv]; exact hz)
    exact ⟨v,hv,(congrArg (fun f : Spec (CommRingCat.of Ω) ⟶ T =>
      f (IsLocalRing.closedPoint Ω)) h).trans he⟩
  · intro h
    have mem : chartPoint av.fromSpec w (IsLocalRing.closedPoint Ω) ∈ u ''ᵁ ⊤ := by
      rw [he]
      obtain ⟨z,hz⟩ := h
      exact ⟨z,trivial,hz⟩
    obtain ⟨v,hv⟩ := point_factor t u base _ (point_base t av.fromSpec hb w) mem
    refine ⟨fun k => v (r.x k),?_,?_⟩
    · rw [← hy]
      exact (ok v w).mpr hv
    · exact (GeometricFamily.Ranked.ChildTags.patchBase_spec _ _).mpr
        ((patch_points r.x r.full r.eqs r.rel _).mpr ⟨v,fun _ => rfl⟩)
end Q473Plus.Effect.Payload
