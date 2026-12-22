import Q473Plus.Effect.TargetVanishing
import Q473Plus.Effect.CoordinatePoint
import Q473Plus.Effect.CoordinateScalar
import Q473Plus.Effect.ScalarEquation
import Q473Plus.Effect.ClosedFactor
import Q473Plus.Effect.OverlapAtlasQuery
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Atlas
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem scalar_app_pull {X Y : Scheme.{0}} (y : Spec (CommRingCat.of Ω) ⟶ X) (f : X ⟶ Y) (V : Y.Opens)
    (h : ⊤ ≤ y ⁻¹ᵁ (f ⁻¹ᵁ V)) (s : Γ(Y,V)) :
    chartScalar y h (f.app V s) = chartScalar (U := V) (y ≫ f) h s := by
  have e := Scheme.Hom.appLE_comp_appLE y f V (f ⁻¹ᵁ V) ⊤ le_rfl h
  rw [Scheme.Hom.appLE_eq_app] at e
  unfold chartScalar
  rw [← ConcreteCategory.comp_apply (f.app V),e]

theorem equation_target_point (E : Fin n → List (Formula K (Fin n))) (i : Fin n) (x : Fin n → Ω)
    (hx : ∀ u, MvPolynomial.eval x (((E i).get u).poly (algebraMap K Ω)) = 0)
    (glue : Atlas.Query.holds (algebraMap K Ω) (Atlas.Query.overlapAtlasQuery 1 E) (Empty.elim : Empty → Ω)) :
    ∃ y : Spec (CommRingCat.of Ω) ⟶ equationTarget E,
      y ≫ equationBase E = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ∧
      hasCoordinates (y ≫ equationCoordinates E) x := by
  obtain ⟨xi,compat⟩ := (Atlas.Query.overlapAtlasQuery_spec (algebraMap K Ω) 1 (map_one _) E).mp glue i x hx
  obtain ⟨w,hw⟩ := coordinate_point x i xi
  let a : Spec (CommRingCat.of Ω) ⟶ targetAmbient K n := prod.lift (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) w
  have ab : a ≫ ambientBase K n = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := prod.lift_fst _ _
  have ah : hasCoordinates (a ≫ ambientProjection K n) x := by
    simpa only [a,ambientProjection,prod.lift_snd] using hw
  have sub : Set.range a ⊆ Set.range (targetInclusion E) := by
    rw [target_range]
    rintro _ ⟨z,rfl⟩
    apply (target_mem_support E _).mpr
    intro j p hp nz
    have hv : ⊤ ≤ a ⁻¹ᵁ ambientPatch K j := by
      intro z' _
      rw [Subsingleton.elim z' z]
      exact (targetAmbient K n).basicOpen_le (ambientEquation j p) nz
    have hxj := (coordinate_open_iff _ _ ah j).mp hv
    obtain ⟨u,rfl⟩ := List.mem_iff_get.mp hp
    have eq := scalar_equation (ambientBase K n) a ab hv (fun k => (ambientProjection K n).app _ (coordRatio k j)) ((E j).get u)
    have val (k : Fin n) : chartScalar a hv ((ambientProjection K n).app _ (coordRatio k j)) = x k / x j :=
      (scalar_app_pull a (ambientProjection K n) _ hv _).trans (coordinate_scalar _ _ ah j k hv)
    simp only [val] at eq
    have zero : a ⁻¹ᵁ (targetAmbient K n).basicOpen (ambientEquation j ((E j).get u)) = ⊥ :=
      (scalar_basicOpen_iff a hv _).mpr (eq.trans (compat j hxj u))
    exact (show z ∉ a ⁻¹ᵁ (targetAmbient K n).basicOpen (ambientEquation j ((E j).get u)) by rw [zero]; simp) nz
  obtain ⟨y,hy⟩ := closed_factor a (targetInclusion E) sub
  exact ⟨y,by rw [equationBase,← Category.assoc,hy,ab],by rw [equationCoordinates,← Category.assoc,hy]; exact ah⟩
end Q473Plus.Effect.Payload
