import Q473Plus.Effect.BaseChangeSeed
import Q473Plus.Effect.RankedTower
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Q473Plus.Effect.ClosedFactor
import Q473Plus.Effect.ClosedSupport
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
variable {B X Y : Scheme.{0}} (U : B.Opens)
theorem lift_open_composite (p : X ⟶ B) (i : Y ⟶ X) (h : ∀ y : Y, p (i y) ∈ U) :
    ∃ v : Y ⟶ U.toScheme, v ≫ U.ι = i ≫ p := by
  have sub : Set.range (i ≫ p) ⊆ Set.range U.ι := by
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨_,h y⟩,rfl⟩
  exact ⟨IsOpenImmersion.lift U.ι _ sub, IsOpenImmersion.lift_fac _ _ _⟩
theorem lift_open_field_point {K : Type} [Field K] (b : Spec (CommRingCat.of K) ⟶ B)
    (h : b (IsLocalRing.closedPoint K) ∈ U) :
    ∃ v : Spec (CommRingCat.of K) ⟶ U.toScheme, v ≫ U.ι = b := by
  have sub : Set.range b ⊆ Set.range U.ι := by
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim y (IsLocalRing.closedPoint K)]
    exact ⟨⟨_,h⟩,rfl⟩
  exact ⟨IsOpenImmersion.lift U.ι _ sub, IsOpenImmersion.lift_fac _ _ _⟩
end Q473Plus.Effect.Payload
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
theorem closed_fibre_dim {K : Type} [Field K] (F : GeometricFamily K)
    {Y : Scheme.{0}} (i : Y ⟶ F.X) [IsClosedImmersion i]
    (hi : Set.range i ⊆ F.total) (b : F.B) :
    topologicalKrullDim ↥((i ≫ F.π) ⁻¹' {b}) ≤
    topologicalKrullDim ↥(Subtype.val ⁻¹' F.total : Set ↥(F.π ⁻¹' {b})) := by
  let f : ↥((i ≫ F.π) ⁻¹' {b}) → ↥(Subtype.val ⁻¹' F.total : Set ↥(F.π ⁻¹' {b})) :=
    fun y => ⟨⟨i y.val, y.property⟩, hi ⟨y.val,rfl⟩⟩
  have h : Topology.IsInducing f := by
    apply (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).mp
    apply (Topology.IsInducing.of_comp_iff Topology.IsInducing.subtypeVal).mp
    exact i.isClosedEmbedding.isInducing.comp Topology.IsInducing.subtypeVal
  exact h.topologicalKrullDim_le
end Q473Plus.Effect.Payload.GeometricFamily
namespace Q473Plus.Effect.Payload
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
theorem open_fiber_dim {B X : Scheme.{0}} (U : B.Opens) (p : X ⟶ B) (b : U.toScheme) :
    topologicalKrullDim ↥(pullback.fst U.ι p ⁻¹' {b}) ≤ topologicalKrullDim ↥(p ⁻¹' {U.ι b}) := by
  let f : ↥(pullback.fst U.ι p ⁻¹' {b}) → ↥(p ⁻¹' {U.ι b}) := fun y =>
    ⟨pullback.snd U.ι p y.val, by
      change p (pullback.snd U.ι p y.val) = U.ι b
      have e : pullback.fst U.ι p y.val = b := y.property
      exact congr($(pullback.condition (f := U.ι) (g := p)) y.val).symm.trans (congrArg U.ι e)⟩
  have emb : IsInducing f := by
    apply (IsEmbedding.subtypeVal.isInducing.of_comp_iff).mp
    exact (pullback.snd U.ι p).isOpenEmbedding.isInducing.comp IsEmbedding.subtypeVal.isInducing
  exact emb.topologicalKrullDim_le
end Q473Plus.Effect.Payload
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Scheme.IdealSheafData
noncomputable section
variable {K : Type} [Field K] (F : GeometricFamily K)
  (op : IsOpen F.base) (cl : IsClosed F.total)

def openBase : F.B.Opens := ⟨F.base, op⟩
def totalIdeal : F.X.IdealSheafData :=
  vanishingIdeal (⟨F.total,cl⟩ : TopologicalSpace.Closeds F.X)

theorem totalIdeal_range : Set.range (F.totalIdeal cl).subschemeι = F.total := by
  rw [totalIdeal,range_subschemeι,coe_support_vanishingIdeal]
  rfl

def closedOverOpen : GeometricFamily K where
  B := (F.openBase op).toScheme
  X := pullback (F.openBase op).ι ((F.totalIdeal cl).subschemeι ≫ F.π)
  π := pullback.fst _ _
  t := (F.openBase op).ι ≫ F.t
  base := Set.univ
  total := Set.univ

theorem closedOverOpen_points {b : Spec (CommRingCat.of K) ⟶ F.B} (hb : F.valid b) :
    ∃ c : Spec (CommRingCat.of K) ⟶ (F.openBase op).toScheme,
      c ≫ (F.openBase op).ι = b ∧ (F.closedOverOpen op cl).valid c ∧
      Nonempty (F.points b ↪ (F.closedOverOpen op cl).points c) := by
  let U := F.openBase op
  let i := (F.totalIdeal cl).subschemeι
  obtain ⟨c,hc⟩ := lift_open_field_point U b hb.2
  refine ⟨c,hc,⟨?_,Set.mem_univ _⟩,?_⟩
  · change c ≫ U.ι ≫ F.t = _
    rw [← Category.assoc,hc,hb.1]
  have lift (x : F.points b) : ∃ y : Spec (CommRingCat.of K) ⟶ (F.totalIdeal cl).subscheme,
      y ≫ i = x.val := by
    apply closed_factor
    change Set.range x.val ⊆ Set.range (F.totalIdeal cl).subschemeι
    rw [F.totalIdeal_range cl]
    rintro _ ⟨p,rfl⟩
    rw [Subsingleton.elim p (IsLocalRing.closedPoint K)]
    exact x.property.2
  choose y hy using lift
  have square (x : F.points b) : c ≫ U.ι = y x ≫ i ≫ F.π := by
    rw [← Category.assoc,hy,x.property.1,hc]
  let l : F.points b → (F.closedOverOpen op cl).points c := fun x =>
    ⟨pullback.lift c (y x) (square x),pullback.lift_fst ..,Set.mem_univ _⟩
  have recover (x : F.points b) : (l x).val ≫ pullback.snd U.ι (i ≫ F.π) ≫ i = x.val := by
    change pullback.lift c (y x) (square x) ≫ pullback.snd U.ι (i ≫ F.π) ≫ i = x.val
    rw [← Category.assoc,pullback.lift_snd,hy]
  refine ⟨⟨l,fun x x' eq => Subtype.ext ?_⟩⟩
  exact (recover x).symm.trans (by rw [eq]; exact recover x')

theorem closedOverOpen_occurs (k : ℕ) (h : F.occurs k) :
    (F.closedOverOpen op cl).occurs k := by
  obtain ⟨b,hb,⟨s⟩⟩ := h
  obtain ⟨c,_,hc,⟨j⟩⟩ := F.closedOverOpen_points op cl hb
  exact ⟨c,hc,⟨s.trans j⟩⟩
end
end Q473Plus.Effect.Payload.GeometricFamily
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
variable {K : Type} [Field K] (A : Ranked K) (op : IsOpen A.family.base)
  (cl : IsClosed A.family.total)

theorem actual_base_dim :
    topologicalKrullDim (A.family.closedOverOpen op cl).B < A.d :=
  A.base_dim

theorem actual_fibre_dim (b : (A.family.closedOverOpen op cl).B) :
    topologicalKrullDim ↥((A.family.closedOverOpen op cl).π ⁻¹' {b}) < A.r := by
  let U := A.family.openBase op
  let i := (A.family.totalIdeal cl).subschemeι
  have sub : Set.range i ⊆ A.family.total := (A.family.totalIdeal_range cl).le
  have hb : U.ι b ∈ A.family.base := b.property
  exact lt_of_le_of_lt ((open_fiber_dim U (i ≫ A.family.π) b).trans
    (A.family.closed_fibre_dim i sub (U.ι b))) (A.fibre_dim _ hb)

def actualChild : Ranked K where
  family := A.family.closedOverOpen op cl
  r := A.r
  d := A.d
  base_dim := lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _) (A.actual_base_dim op cl)
  fibre_dim := fun b _ => lt_of_le_of_lt (topologicalKrullDim_subspace_le _ _)
    (A.actual_fibre_dim op cl b)

theorem actualChild_occurs (k : ℕ) (h : A.family.occurs k) :
    (A.actualChild op cl).family.occurs k :=
  A.family.closedOverOpen_occurs op cl k h

def actualSmaller {P : Ranked K} (a : Smaller rank P)
    (o : IsOpen a.val.family.base) (c : IsClosed a.val.family.total) :
    Smaller rank P := ⟨a.val.actualChild o c,a.property⟩

theorem actualSmaller_occurs {P : Ranked K} (a : Smaller rank P)
    (o : IsOpen a.val.family.base) (c : IsClosed a.val.family.total)
    (k : ℕ) (h : a.val.family.occurs k) :
    (actualSmaller a o c).val.family.occurs k :=
  a.val.actualChild_occurs o c k h
end
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
