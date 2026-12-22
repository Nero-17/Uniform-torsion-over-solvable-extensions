import Q473Plus.Effect.ProjectiveGraphMap
import Q473Plus.Effect.GraphGeometricUnit
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety Q473.ModelBridge Q473.DepthBridge
open Q473.DepthBridge.GeometricDescent
namespace Q473Plus.Effect.Atlas.Query
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] (A : AbelianVariety K)
noncomputable def geometricMark {P : Scheme.{0}} (a : (cover A.obj).left ⟶ P)
    (x : A.Points) : (geometricSpec K).left ⟶ P := (lift (A := A) (𝟙 _) x).left ≫ a

theorem geometricMark_factor {P : Scheme.{0}} (π : P ⟶ (geometricSpec K).left) (a : (cover A.obj).left ⟶ P)
    (ha : a ≫ π = (scalar A.obj).left) (x : A.Points) :
    geometricMark A a x ≫ π = 𝟙 _ := by
  rw [geometricMark, Category.assoc, ha]
  exact congrArg (fun f : geometricSpec K ⟶ geometricSpec K => f.left)
    (lift_scalar (A := A) (𝟙 _) x)

theorem mark_lift (u : (geometricSpec K).left ⟶ (cover A.obj).left) (hu : u ≫ (scalar A.obj).left = 𝟙 _) :
    ∃ x : A.Points, (lift (A := A) (𝟙 _) x).left = u := by
  let v : geometricSpec K ⟶ cover A.obj := Over.homMk u (by
    change u ≫ (scalar A.obj).left ≫ (geometricSpec K).hom = _
    rw [← Category.assoc, hu, Category.id_comp])
  refine ⟨v ≫ projection A.obj,?_⟩
  apply pullback.hom_ext
  · exact pullback.lift_fst _ _ _
  · exact (pullback.lift_snd _ _ _).trans hu.symm

theorem mark_injective {P : Scheme.{0}} (a : (cover A.obj).left ⟶ P) [Mono a] :
    Function.Injective (geometricMark A a) := by
  intro x y h
  have e : lift (A := A) (𝟙 _) x = lift (A := A) (𝟙 _) y := by
    ext1
    exact (cancel_mono a).mp h
  rw [← lift_projection (A := A) (𝟙 _) x, e, lift_projection]

theorem mark_induced {P : Scheme.{0}} (π : P ⟶ (geometricSpec K).left) (a b : (cover A.obj).left ⟶ P)
    (ha : a ≫ π = (scalar A.obj).left) (hb : b ≫ π = (scalar A.obj).left)
    (u : (cover A.obj).left ⟶ (cover A.obj).left) (h : u ≫ b = a) :
    ∃ f : cover A.obj ⟶ A.obj, ∀ x : A.Points,
      geometricMark A b (graphEval (A := A) f (𝟙 _) x) = geometricMark A a x := by
  have hu : u ≫ (scalar A.obj).left = (scalar A.obj).left := by
    exact (congrArg (fun x => u ≫ x) hb.symm).trans ((Category.assoc _ _ _).symm.trans ((congrArg (fun x => x ≫ π) h).trans ha))
  let v : cover A.obj ⟶ cover A.obj := Over.homMk u (by
    change u ≫ (scalar A.obj).left ≫ (geometricSpec K).hom = _
    rw [← Category.assoc,hu]; rfl)
  refine ⟨v ≫ projection A.obj, fun x => ?_⟩
  let w := lift (A := A) (𝟙 _) x
  obtain ⟨y,hy⟩ := mark_lift A (w.left ≫ u) (by
    rw [Category.assoc, hu]
    exact congrArg (fun f : geometricSpec K ⟶ geometricSpec K => f.left)
      (lift_scalar (A := A) (𝟙 _) x))
  have ey : lift (A := A) (𝟙 _) y = w ≫ v := by ext1; exact hy
  have hg : graphEval (A := A) (v ≫ projection A.obj) (𝟙 _) x = y := by
    change w ≫ v ≫ projection A.obj = y
    rw [← Category.assoc,← ey,lift_projection]
  rw [hg,geometricMark,hy,Category.assoc,h]
  rfl

theorem unit_of_projective_graph {P : Scheme.{0}} (π : P ⟶ (geometricSpec K).left)
    (a b : (cover A.obj).left ⟶ P) [IsClosedImmersion a] [IsClosedImmersion b]
    (ha : a ≫ π = (scalar A.obj).left) (hb : b ≫ π = (scalar A.obj).left)
    (same : Set.range (geometricMark A a) = Set.range (geometricMark A b))
    (law : ((geometricSpec K).left ⟶ P) → ((geometricSpec K).left ⟶ P) →
      ((geometricSpec K).left ⟶ P) → Prop)
    (src : ∀ x y z, law (geometricMark A a x) (geometricMark A a y) (geometricMark A a z) ↔ x+y=z)
    (dst : ∀ x y z, law (geometricMark A b x) (geometricMark A b y) (geometricMark A b z) ↔ x+y=z) :
    ∃ u : (↥(geometricEndRing A))ˣ, ∀ x, geometricMark A b (u.val.val x) = geometricMark A a x := by
  have hs : Smooth (scalar A.obj).left := by
    have := A.smooth
    change Smooth (pullback.snd A.obj.hom (geometricSpec K).hom)
    infer_instance
  let p : (cover A.obj).left ⟶ Spec (.of (AlgebraicClosure K)) := (scalar A.obj).left
  have hp : Smooth p := by
    have := A.smooth
    change Smooth (pullback.snd A.obj.hom (geometricSpec K).hom)
    infer_instance
  have red : IsReduced (cover A.obj).left := Q473.CountBridge.reduced_smooth_over_field p
  let q : P ⟶ Spec (.of (AlgebraicClosure K)) := π
  have hqa : a ≫ q = p := ha
  have hqb : b ≫ q = p := hb
  have fta : LocallyOfFiniteType (a ≫ q) := by rw [hqa]; infer_instance
  have ftb : LocallyOfFiniteType (b ≫ q) := by rw [hqb]; infer_instance
  have aux (c : (cover A.obj).left ⟶ P) (hc : c ≫ π = (scalar A.obj).left)
      (z : (geometricSpec K).left ⟶ P) (hz : z ≫ π = 𝟙 _) :
      (∃ x, x ≫ c = z) ↔ z ∈ Set.range (geometricMark A c) := by
    constructor
    · rintro ⟨x,rfl⟩
      rw [Category.assoc,hc] at hz
      obtain ⟨w,rfl⟩ := mark_lift A x hz
      exact ⟨w,rfl⟩
    · rintro ⟨w,rfl⟩
      exact ⟨(lift (A := A) (𝟙 _) w).left,rfl⟩
  obtain ⟨e,he,hi⟩ := projective_graph_map (K := AlgebraicClosure K) q a b
    (fun z hz => (aux a ha z hz).trans (same.symm ▸ (aux b hb z hz).symm))
  obtain ⟨f,hf⟩ := mark_induced A π a b ha hb e.hom he
  obtain ⟨g,hg⟩ := mark_induced A π b a hb ha e.inv hi
  let v : A.Points ≃+ A.Points := {
    toFun := graphEval (A := A) f (𝟙 _)
    invFun := graphEval (A := A) g (𝟙 _)
    left_inv := fun x => mark_injective A a ((hg _).trans (hf x))
    right_inv := fun x => mark_injective A b ((hf _).trans (hg x))
    map_add' := fun x y => by
      symm
      apply (dst _ _ _).mp
      rw [hf,hf,hf]
      exact (src _ _ _).mpr rfl }
  exact ⟨graphGeometricUnit v f g (fun _ => rfl) (fun _ => rfl),hf⟩
end Q473Plus.Effect.Atlas.Query
