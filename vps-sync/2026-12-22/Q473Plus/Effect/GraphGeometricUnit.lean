import Q473.DepthBridge.GeometricGalois
import Q473.DepthBridge.BinaryScheme
import Q473Plus.Effect.GraphAddEquiv
noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.ModelBridge Q473.DepthBridge
open Q473.DepthBridge.GeometricDescent
namespace Q473Plus.Effect.Atlas.Query
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] {A : AbelianVariety K}
  {S T : Over (Spec (.of K))}

def graphEval (f : cover A.obj ⟶ A.obj) (p : T ⟶ geometricSpec K)
    (x : A.sections T) : A.sections T := lift (A := A) p x ≫ f

theorem graphEval_natural (f : cover A.obj ⟶ A.obj) (v : S ⟶ T)
    (p : T ⟶ geometricSpec K) (x : A.sections T) :
    A.restrict v (graphEval (A := A) f p x) =
      graphEval (A := A) f (v ≫ p) (A.restrict v x) := by
  have h : v ≫ lift (A := A) p x = lift (A := A) (v ≫ p) (A.restrict v x) := by
    ext1
    apply CategoryTheory.Limits.pullback.hom_ext
    · change (v.left ≫ CategoryTheory.Limits.pullback.lift _ _ _) ≫ _ = _
      simp [lift, AbelianVariety.restrict]
    · change (v.left ≫ CategoryTheory.Limits.pullback.lift _ _ _) ≫ _ = _
      simp [lift]
  change v ≫ lift (A := A) p x ≫ f = _
  rw [← Category.assoc, h]
  rfl

theorem graphEval_geometric (f : cover A.obj ⟶ A.obj) (e : AddMonoid.End A.Points)
    (realize : ∀ x : A.Points, graphEval (A := A) f (𝟙 _) x = e x) :
    IsGeometricEnd A e := by
  obtain ⟨P, b, nat⟩ := product_exists A A
  have : Smooth P.obj.hom := P.smooth
  let X := cover P.obj
  let x := (b X (projection P.obj)).1
  let y := (b X (projection P.obj)).2
  have h : graphEval (A := A) f (scalar P.obj) (x + y) =
      graphEval (A := A) f (scalar P.obj) x + graphEval (A := A) f (scalar P.obj) y := by
    apply cover_ext (A := A) (T := P.obj)
    intro u hu
    change A.restrict u (graphEval (A := A) f (scalar P.obj) (x + y)) =
      A.restrict u (graphEval (A := A) f (scalar P.obj) x + graphEval (A := A) f (scalar P.obj) y)
    rw [map_add, graphEval_natural, graphEval_natural, graphEval_natural, hu, map_add,
      realize, realize, realize, map_add]
  have hadd (T : Over (Spec (.of K))) (p : T ⟶ geometricSpec K) (a b' : A.sections T) :
      graphEval (A := A) f p (a + b') = graphEval (A := A) f p a + graphEval (A := A) f p b' := by
    let u := lift (A := P) p ((b T).symm (a,b'))
    have hu : (A.restrict u x, A.restrict u y) = (a,b') := by
      have g := nat u (projection P.obj)
      rw [show P.restrict u (projection P.obj) = (b T).symm (a,b') from
        lift_projection (A := P) p _ , AddEquiv.apply_symm_apply] at g
      exact g.symm
    have eq := congrArg (A.restrict u) h
    rw [map_add, graphEval_natural, graphEval_natural, graphEval_natural, map_add,
      show u ≫ scalar P.obj = p from lift_scalar (A := P) p _,
      show A.restrict u x = a from congrArg Prod.fst hu,
      show A.restrict u y = b' from congrArg Prod.snd hu] at eq
    exact eq
  refine ⟨⟨fun T p => AddMonoidHom.mk' (graphEval (A := A) f p) (hadd T p),
    fun v p x => (graphEval_natural f v p x).symm⟩, ?_⟩
  exact AddMonoidHom.ext realize

def graphGeometricUnit (e : A.Points ≃+ A.Points) (f g : cover A.obj ⟶ A.obj)
    (hf : ∀ x : A.Points, graphEval (A := A) f (𝟙 _) x = e x)
    (hg : ∀ x : A.Points, graphEval (A := A) g (𝟙 _) x = e.symm x) :
    (↥(geometricEndRing A))ˣ where
  val := ⟨e.toAddMonoidHom, graphEval_geometric f _ hf⟩
  inv := ⟨e.symm.toAddMonoidHom, graphEval_geometric g _ hg⟩
  val_inv := Subtype.ext (AddMonoidHom.ext fun x => e.apply_symm_apply x)
  inv_val := Subtype.ext (AddMonoidHom.ext fun x => e.symm_apply_apply x)
theorem graph_geometric_unit {P Q : Type*} (src : A.Points ≃ P) (dst : A.Points ≃ Q)
    (points : P ≃ Q) (G : P → P → P → Prop) (H : Q → Q → Q → Prop)
    (source : ∀ a b c, G (src a) (src b) (src c) ↔ a + b = c)
    (target : ∀ a b c, H (dst a) (dst b) (dst c) ↔ a + b = c)
    (intertwine : ∀ x y z, G x y z ↔ H (points x) (points y) (points z))
    (f g : cover A.obj ⟶ A.obj)
    (hf : ∀ x : A.Points, dst (graphEval (A := A) f (𝟙 _) x) = points (src x))
    (hg : ∀ x : A.Points, src (graphEval (A := A) g (𝟙 _) x) = points.symm (dst x)) :
    ∃ u : (↥(geometricEndRing A))ˣ, (∀ x, dst (u.val.val x) = points (src x)) ∧
      (∀ x, src ((u⁻¹).val.val x) = points.symm (dst x)) := by
  let e := graphAddEquiv src dst points G H source target intertwine
  have h (x) : dst (e x) = points (src x) :=
    graphAddEquiv_points src dst points G H source target intertwine x
  have hi (x) : src (e.symm x) = points.symm (dst x) := by
    apply points.injective
    rw [← h, AddEquiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ⟨graphGeometricUnit e f g (fun x => dst.injective ((hf x).trans (h x).symm))
    (fun x => src.injective ((hg x).trans (hi x).symm)), h, hi⟩
end Q473Plus.Effect.Atlas.Query
