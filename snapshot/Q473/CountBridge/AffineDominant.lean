import Q473.CountBridge.IntegralOpen
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473.CountBridge
universe u

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- Affine neighbourhood in the smooth locus meeting a prescribed open. -/
theorem smooth_affine_inside [PerfectField k] [IsIntegral X]
    (p : X ⟶ ptSpec k) [LocallyOfFiniteType p]
    (V : Set X) (ho : IsOpen V) (hn : V.Nonempty) :
    ∃ U : X.Opens, IsAffine U ∧ Nonempty U ∧ (U : Set X) ⊆ V ∧
      Smooth (U.ι ≫ p) ∧ IsDominant U.ι := by
  have : LocallyOfFinitePresentation p := inferInstance
  obtain ⟨x, hx, hs⟩ := dense_iff_inter_open.mp p.dense_smoothLocus_of_perfectField V ho hn
  obtain ⟨_, ⟨U : X.Opens, hU, rfl⟩, hxU, le⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open
      (show x ∈ V ∩ (p.smoothLocus : Set X) from ⟨hx, hs⟩) (ho.inter p.smoothLocus.isOpen)
  refine ⟨U, hU, ⟨⟨x, hxU⟩⟩, fun _ h => (le h).1, ?_,
    Opens.isDominant_ι (U.isOpen.dense ⟨x, hxU⟩)⟩
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  rw [← Scheme.Hom.preimage_smoothLocus_eq, ← top_le_iff]
  exact fun y _ => (le y.property).2

/-- Only smooth integral affine schemes over the field occur in this
local problem. There is no prescribed open and no choice of a stratum. -/
def SmoothAffineFactorisation (k : Type u) [Field k] : Prop :=
  ∀ (T S : Scheme.{u}) (t : T ⟶ S) (s : S ⟶ ptSpec k),
    IsIntegral T → IsIntegral S → IsAffine T → IsAffine S →
    Smooth (t ≫ s) → Smooth s → IsDominant t → LocallyOfFiniteType t →
    ∃ (U B A : Scheme.{u}) (j : U ⟶ T) (a : A ⟶ S) (π : B ⟶ A) (x : U ⟶ B),
      Nonempty U ∧ IsOpenImmersion j ∧ IsOpenImmersion a ∧
      IsAffine A ∧ AlgebraicGeometry.IsFinite π ∧ j ≫ t = x ≫ π ≫ a ∧
      (AlgebraicGeometry.IsFinite x ∨ ∃ e : ℕ, 0 < e ∧ SmoothOfRelativeDimension e x ∧
        GeometricallyIrreducible x ∧ IsAffine U ∧ Smooth (π ≫ a ≫ s) ∧ IrreducibleSpace B)

theorem integralOpen_of_smooth_affine [PerfectField k] (h : SmoothAffineFactorisation k) :
    IntegralOpenInput k := by
  intro T S t s ht hs hd ft _ fs _ V ho hn
  obtain ⟨A, hA, nA, sub, smA, _⟩ := smooth_affine_inside s V ho hn
  obtain ⟨y, hy, z, hz⟩ := dense_iff_inter_open.mp t.denseRange _ A.isOpen
    (show (A : Set S).Nonempty from ⟨nA.some.val, nA.some.property⟩)
  obtain ⟨U, hU, nU, le, smU, dom⟩ := smooth_affine_inside (t ≫ s)
    (t ⁻¹ᵁ A) (t ⁻¹ᵁ A).isOpen ⟨z, show t z ∈ A by rw [hz]; exact hy⟩
  let f := t.resLE A U le
  have eq : f ≫ A.ι = U.ι ≫ t := t.resLE_comp_ι le
  have fd : IsDominant (f ≫ A.ι) := by rw [eq]; infer_instance
  have ff : LocallyOfFiniteType (f ≫ A.ι) := by rw [eq]; infer_instance
  have sm : Smooth (f ≫ A.ι ≫ s) := by rw [← Category.assoc, eq, Category.assoc]; exact smU
  obtain ⟨W, B, C, j, a, π, x, nw, hj, ha, hc, hp, e, m⟩ :=
    h U A f (A.ι ≫ s) (isIntegral_of_isOpenImmersion U.ι) (isIntegral_of_isOpenImmersion A.ι)
      hU hA sm smA (IsDominant.of_comp_of_isOpenImmersion f A.ι)
      (locallyOfFiniteType_of_comp f A.ι)
  refine ⟨W, B, C, j ≫ U.ι, a ≫ A.ι, π, x, nw, inferInstance, inferInstance, ?_, hc, hp, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact sub (a v).property
  · rw [Category.assoc, ← eq, ← Category.assoc, e, Category.assoc, Category.assoc]
  · rw [Category.assoc a]
    exact m

end Q473.CountBridge
