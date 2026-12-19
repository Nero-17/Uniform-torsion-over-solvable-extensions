import Q473.Division.FixedImage
import Q473.CountBridge.SmoothReduced
import Q473.CountBridge.ClosedFibre

/-! Closed subgroups and the representability of the induced map.
    No field-of-definition hypothesis occurs in the closed subgroup theorem. -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q473.Variety IntermediateField

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K]

/-- The reduced connected closed subgroup theorem in characteristic zero.
The closed subset is already given over F. It need not arise as an image.
The last condition says the immersion is a homomorphism on geometric points. -/
def ClosedSubgroupVariety (A : AbelianVariety K) : Prop :=
  ∀ (F : IntermediateField K (AlgebraicClosure K)), FiniteDimensional K F →
    ∀ Z : Set (fieldAmbient F A), IsClosed Z → _root_.IsConnected Z →
      (∃ S : AddSubgroup A.Points, ∀ x, supportOver F A x ∈ Z ↔ x ∈ S) →
      ∃ (Y : AbelianVariety F) (j : Y.obj.left ⟶ fieldAmbient F A)
        (k : Y.sections (fieldTest F) →+ A.Points),
        IsClosedImmersion j ∧ j ≫ pullback.snd _ _ = Y.obj.hom ∧ Set.range j = Z ∧
        ∀ y, pointOver F A (k y) = (show fieldTest F ⟶ Y.obj from y).left ≫ j

variable {F : IntermediateField K (AlgebraicClosure K)} {A : AbelianVariety K}
    {B : AbelianVariety (AlgebraicClosure K)} {Y : AbelianVariety F}
    {j : Y.obj.left ⟶ fieldAmbient F A} [IsClosedImmersion j]
    {k : Y.sections (fieldTest F) →+ A.Points}

theorem closed_inclusion_injective
    (hk : ∀ y, pointOver F A (k y) = (show fieldTest F ⟶ Y.obj from y).left ≫ j) :
    Function.Injective k := by
  intro x y h
  change (show fieldTest F ⟶ Y.obj from x) = (show fieldTest F ⟶ Y.obj from y)
  ext1
  apply (cancel_mono j).mp
  rw [← hk, ← hk, h]

theorem represented_factor_of_closed
    {f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points}
    {u : B.obj.left ⟶ fieldAmbient F A}
    (hu : u ≫ pullback.snd _ _ = B.obj.hom ≫ (fieldTest F).hom)
    (hpt : ∀ x, pointOver F A (f x) = (show CMBasePoint _ ⟶ B.obj from x).left ≫ u)
    (hj : j ≫ pullback.snd _ _ = Y.obj.hom) (him : Set.range j = Set.range u)
    (hk : ∀ y, pointOver F A (k y) = (show fieldTest F ⟶ Y.obj from y).left ≫ j)
    (he : ∀ y, supportOver F A y ∈ Set.range u ↔ y ∈ f.range) :
    ∃ i : B.sections (CMBasePoint (AlgebraicClosure K)) →+ Y.sections (fieldTest F),
      RepresentedHom B Y (fieldTest F).hom i ∧ Function.Surjective i ∧
      (∀ x, k (i x) = f x) ∧ ∀ x, (show geometricSpec K ⟶ A.obj from f x).left =
        (show fieldTest F ⟶ Y.obj from i x).left ≫ j ≫ pullback.fst _ _ := by
  let : Smooth B.obj.hom := B.smooth
  let : AlgebraicGeometry.IsReduced B.obj.left :=
    Q473.CountBridge.reduced_smooth_over_field B.obj.hom
  obtain ⟨v, hv⟩ := Q473.CountBridge.lift_through_closed j u him.ge
  have hbase : v ≫ Y.obj.hom = B.obj.hom ≫ (fieldTest F).hom := by
    rw [← hj, ← Category.assoc, hv, hu]
  let i : B.sections (CMBasePoint (AlgebraicClosure K)) → Y.sections (fieldTest F) :=
    fun x => Over.homMk ((show CMBasePoint _ ⟶ B.obj from x).left ≫ v) (by
      have hx : (show CMBasePoint _ ⟶ B.obj from x).left ≫ B.obj.hom = 𝟙 _ :=
        (show CMBasePoint _ ⟶ B.obj from x).w
      rw [Category.assoc, hbase, ← Category.assoc, hx]
      exact Category.id_comp (fieldTest F).hom)
  have hi (x) : pointOver F A (k (i x)) = pointOver F A (f x) := by
    rw [hk, hpt]
    change ((show CMBasePoint _ ⟶ B.obj from x).left ≫ v) ≫ j = _
    rw [Category.assoc, hv]
  have hki (x) : k (i x) = f x := by
    change (show geometricSpec K ⟶ A.obj from k (i x)) =
      (show geometricSpec K ⟶ A.obj from f x)
    ext1
    have h := congrArg (fun a => a ≫ pullback.fst A.obj.hom (baseSpecMap F)) (hi x)
    rw [pointOver_fst, pointOver_fst] at h
    exact h
  have hinj := closed_inclusion_injective hk
  have hadd (x y) : i (x+y) = i x + i y := by
    apply hinj
    rw [map_add, hki, hki, hki, map_add]
  refine ⟨AddMonoidHom.mk' i hadd, ⟨v, hbase, fun _ => rfl⟩, ?_, hki, ?_⟩
  · intro y
    have hmem : supportOver F A (k y) ∈ Set.range u := by
      rw [← him, supportOver, hk]
      exact ⟨_, rfl⟩
    obtain ⟨x, hx⟩ := (he _).mp hmem
    exact ⟨x, hinj ((hki x).trans hx)⟩
  · intro x
    have h := (hi x).symm.trans (hk (i x))
    have h' := congrArg (fun a => a ≫ pullback.fst A.obj.hom (baseSpecMap F)) h
    rw [pointOver_fst, Category.assoc] at h'
    exact h'

end Q473.Division

