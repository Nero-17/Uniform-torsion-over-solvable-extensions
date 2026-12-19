import Q473.Division.FiniteEtaleOrder
import Q473.Division.IsogenyClosedPoints
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! The geometric kernel of a finite étale homomorphism and the rank of the morphism. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

variable {K : Type} [Field K]

/-- Over a field the rank of a finite flat scheme is the dimension of its
algebra of global sections. -/
theorem finiteEtaleOrder_eq_finrank (Y : Over (Spec (.of K))) [IsFinite Y.hom] [Flat Y.hom]
    (p : Spec (.of K)) : finiteEtaleOrder Y = Y.hom.finrank p := by
  have : IsAffine Y.left := isAffine_of_isAffineHom Y.hom
  let φ := (Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appTop
  have hφ : Y.left.toSpecΓ ≫ Spec.map φ = Y.hom := by
    unfold φ
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have he : Spec.map φ = inv Y.left.toSpecΓ ≫ Y.hom := by
    rw [← hφ, IsIso.inv_hom_id_assoc]
  let := finiteEtaleAlgebra Y
  have : Module.Finite K Γ(Y.left, ⊤) :=
    (IsFinite.SpecMap_iff φ).mp (by rw [he]; infer_instance)
  have hr : (Spec.map φ).finrank = Y.hom.finrank := by
    rw [he, Scheme.Hom.finrank_comp_left_of_isIso]
  rw [← hr]
  have h := Scheme.Hom.finrank_SpecMap_algebraMap K Γ(Y.left, ⊤) p
  rw [Module.rankAtStalk_eq_finrank_of_free] at h
  exact h.symm

variable {A B : AbelianVariety K} (f : GroundMap A B)

private def baseZero (B : AbelianVariety K) : CMBasePoint K ⟶ B.obj :=
  (0 : B.sections (CMBasePoint K))

/-- The equation cutting out the kernel on a test scheme. -/
private theorem isogenyMap_zero_iff (T : Over (Spec (.of K))) (x : T ⟶ A.obj) :
    x.left ≫ (isogenyMap f).left = T.hom ≫ (baseZero B).left ↔ f.app T x = 0 := by
  let t : T ⟶ CMBasePoint K := Over.homMk T.hom (Category.comp_id _)
  have hz : B.restrict t (0 : B.sections (CMBasePoint K)) = 0 := map_zero _
  rw [isogenyMap_app, ← hz]
  constructor
  · intro h
    change (x ≫ isogenyMap f) = (t ≫ baseZero B)
    ext1
    exact h
  · intro h
    exact congrArg (fun u : T ⟶ B.obj => u.left) h

/-- The zero fibre represents the kernel on all test schemes. -/
private theorem kernel_fibre_equiv (T : Over (Spec (.of K))) :
    Nonempty ((T ⟶ Over.mk (pullback.snd (isogenyMap f).left (baseZero B).left)) ≃
      ↥(f.app T).ker) := by
  let Y := Over.mk (pullback.snd (isogenyMap f).left (baseZero B).left)
  let p : Y ⟶ A.obj := Over.homMk (pullback.fst (isogenyMap f).left (baseZero B).left) (by
    have h := congrArg (fun g => g ≫ B.obj.hom)
      (pullback.condition (f := (isogenyMap f).left) (g := (baseZero B).left))
    rw [Category.assoc, Category.assoc, (isogenyMap f).w, (baseZero B).w] at h
    exact h.trans (Category.comp_id _))
  have eq (y : T ⟶ Y) : (y ≫ p).left ≫ (isogenyMap f).left = T.hom ≫ (baseZero B).left := by
    have h : p.left ≫ (isogenyMap f).left = Y.hom ≫ (baseZero B).left := pullback.condition
    rw [Over.comp_left, Category.assoc, h, ← Category.assoc, y.w]
  let project : (T ⟶ Y) → ↥(f.app T).ker := fun y =>
    ⟨y ≫ p, (isogenyMap_zero_iff f T _).mp (eq y)⟩
  refine ⟨Equiv.ofBijective project ⟨?_, ?_⟩⟩
  · intro x y h
    ext1
    apply pullback.hom_ext
    · exact congrArg (fun a : T ⟶ A.obj => a.left) (congrArg Subtype.val h)
    · exact x.w.trans y.w.symm
  · intro x
    let a : T ⟶ A.obj := x.val
    have ha := (isogenyMap_zero_iff f T a).mpr x.property
    let y : T ⟶ Y := Over.homMk (pullback.lift a.left T.hom ha) (pullback.lift_snd _ _ _)
    refine ⟨y, Subtype.ext ?_⟩
    change (y ≫ p) = a
    ext1
    exact pullback.lift_fst _ _ _

variable [IsFinite (isogenyMap f).left] [Etale (isogenyMap f).left]

/-- Pull back along the zero section, compute the rank of the fibre,
and use connectedness to identify the rank at every point of the target. -/
theorem isogeny_kernel_card (b : B.obj.left) :
    Nat.card f.pts.ker = (isogenyMap f).left.finrank b := by
  let Y := Over.mk (pullback.snd (isogenyMap f).left (baseZero B).left)
  have : IsFinite Y.hom := by
    change IsFinite (pullback.snd (isogenyMap f).left (baseZero B).left)
    infer_instance
  have : Etale Y.hom := by
    change Etale (pullback.snd (isogenyMap f).left (baseZero B).left)
    infer_instance
  have : GeometricallyConnected B.obj.hom := B.connected
  have : ConnectedSpace B.obj.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton B.obj.hom
  obtain ⟨e⟩ := kernel_fibre_equiv f (geometricSpec K)
  calc
    Nat.card f.pts.ker = Nat.card (geometricSpec K ⟶ Y) := Nat.card_congr e.symm
    _ = finiteEtaleOrder Y := finite_etale_order Y
    _ = Y.hom.finrank (IsLocalRing.closedPoint K) :=
      finiteEtaleOrder_eq_finrank Y (IsLocalRing.closedPoint K)
    _ = (isogenyMap f).left.finrank ((baseZero B).left (IsLocalRing.closedPoint K)) :=
      Scheme.Hom.finrank_pullback_snd (isogenyMap f).left (baseZero B).left _
    _ = (isogenyMap f).left.finrank b :=
      (isogenyMap f).left.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _

theorem isogeny_kernel_finite : Finite f.pts.ker := by
  let a := (baseZero A).left (IsLocalRing.closedPoint K)
  apply Nat.finite_of_card_ne_zero
  rw [isogeny_kernel_card f ((isogenyMap f).left a)]
  exact Nat.ne_of_gt ((isogenyMap f).left.one_le_finrank_map a)

theorem isogeny_kernel_rank :
    Finite f.pts.ker ∧ ∀ b : B.obj.left, Nat.card f.pts.ker = (isogenyMap f).left.finrank b :=
  ⟨isogeny_kernel_finite f, isogeny_kernel_card f⟩

end Q473.Division
