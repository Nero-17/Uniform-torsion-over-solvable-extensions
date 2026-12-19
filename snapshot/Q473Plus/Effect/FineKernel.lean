import Q473Plus.Effect.GroundDegree
namespace Q473Plus.Effect.RankTables
open Q473.Main Q473.Variety Q473.DepthBridge Q473.ModelBridge Q473.PrimeBridge
variable {K : Type} [Field K] (A : AbelianVariety K) (N : ℕ)

/-- Universal property of the specified isogeny over the algebraic closure,
restricted to geometric endomorphisms. -/
def MilneGeometricFactor : Prop :=
  ∀ f : ↥(geometricEndRing A), Function.Surjective f.val → Finite f.val.ker →
    ∀ y : ↥(geometricEndRing A), f.val.ker ≤ y.val.ker →
      ∃ z : ↥(geometricEndRing A), ∀ x, z.val (f.val x) = y.val x

variable {G : Type} [AddCommGroup G]
noncomputable def divisionAction (e : ↥(division A.Points N) ≃+ G) :
    ↥(geometricEndRing A) →+* AddMonoid.End G := by
  let t (y : ↥(geometricEndRing A)) : ↥(division A.Points N) →+ ↥(division A.Points N) :=
    { toFun := fun x => ⟨y.val x.val,by
        change N • y.val x.val = 0
        rw [← map_nsmul,show N • x.val = 0 from x.property,map_zero]⟩
      map_zero' := Subtype.ext (map_zero y.val)
      map_add' := fun a b => Subtype.ext (map_add y.val a.val b.val) }
  refine { toFun := fun y => e.toAddMonoidHom.comp ((t y).comp e.symm.toAddMonoidHom)
           map_zero' := ?_, map_one' := ?_, map_add' := ?_, map_mul' := ?_ }
  · ext x
    exact e.apply_symm_apply x
  · intro a b
    ext x
    change e (t (a*b) (e.symm x)) = e (t a (e.symm (e (t b (e.symm x)))))
    rw [e.symm_apply_apply]
    rfl
  · ext x
    exact (congrArg e (show t 0 (e.symm x) = 0 from Subtype.ext rfl)).trans (map_zero e)
  · intro a b
    ext x
    exact map_add e (t a (e.symm x)) (t b (e.symm x))

theorem divisionAction_kernel [NumberField K] (analytic : GeometricUniformisation)
    (factor : MilneGeometricFactor A) (hn : 0 < N)
    (e : ↥(division A.Points N) ≃+ G) (y : ↥(geometricEndRing A)) :
    divisionAction A N e y = 0 ↔ ∃ z, y = N • z := by
  constructor
  · intro h
    obtain ⟨ι,u,_⟩ := ((analytic_from_geometric_uniformisation analytic).1 K).1 A
    let f : ↥(geometricEndRing A) := ⟨(GroundMap.times A N).pts,(GroundMap.times A N).asEnd.property.1⟩
    have hfin : Finite f.val.ker := (A.division_card_eq ι u N hn).1
    have hker : f.val.ker ≤ y.val.ker := by
      intro x hx
      let a : ↥(division A.Points N) := ⟨x,hx⟩
      have he := congrArg (fun t : AddMonoid.End G => t (e a)) h
      let b : ↥(division A.Points N) := ⟨y.val (e.symm (e a)).val,by
        change N • y.val _ = 0
        rw [← map_nsmul,show N • (e.symm (e a)).val = 0 from (e.symm (e a)).property,map_zero]⟩
      have hb : b = 0 := e.injective ((show e b = 0 from he).trans (map_zero e).symm)
      have eq : y.val (e.symm (e a)).val = 0 := congrArg Subtype.val hb
      rw [e.symm_apply_apply] at eq
      exact eq
    obtain ⟨z,hz⟩ := factor f (A.divisible_of_uniformisation ι u N hn) hfin y hker
    refine ⟨z,Subtype.ext (AddMonoidHom.ext fun x => ?_)⟩
    exact (hz x).symm.trans (map_nsmul z.val N x)
  · rintro ⟨z,rfl⟩
    rw [map_nsmul]
    ext x
    change N • (divisionAction A N e z x) = 0
    obtain ⟨a,ha⟩ := e.surjective (divisionAction A N e z x)
    rw [← ha,← map_nsmul,show N • a = 0 from Subtype.ext a.property,map_zero]

theorem fine_kernel [NumberField K] (analytic : GeometricUniformisation)
    (factor : MilneGeometricFactor A) {E : Type} [Ring E] (u : ℕ)
    (e : ↥(division A.Points (3^u)) ≃+ G × G) (identify : E ≃+* ↥(geometricEndRing A))
    (ρ : E →+* AddMonoid.End (G × G))
    (compatible : ∀ y x, (e.symm (ρ y (e x))).val = (identify y).val x.val) :
    ∀ y, ρ y = 0 → ∃ z, y = (3:ℕ)^u • z := by
  intro y hy
  have eq : divisionAction A (3^u) e (identify y) = 0 := by
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := e.surjective x
    have h := compatible y (e.symm (e a))
    rw [hy] at h
    have hz : (identify y).val (e.symm (e a)).val = 0 := h.symm.trans
      (congrArg Subtype.val (map_zero e.symm))
    apply e.symm.injective
    change e.symm (e _) = e.symm 0
    rw [e.symm_apply_apply,map_zero]
    exact Subtype.ext hz
  obtain ⟨z,hz⟩ := (divisionAction_kernel A (3^u) analytic factor (by positivity) e _).mp eq
  refine ⟨identify.symm z,identify.injective ?_⟩
  rw [map_nsmul,identify.apply_symm_apply,hz]
end Q473Plus.Effect.RankTables
