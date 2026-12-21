import Q473.Division.KernelComponent
import Q473.Division.ClosedField
import Q473.Division.SimpleDimension
import Q473.CountBridge.Dimension

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge TopologicalSpace Q473.Division
namespace Q473Plus.Lie.Grid.Model
private theorem component_subgroup48 {X G : Type*} [TopologicalSpace X] [NoetherianSpace X]
    [AddCommGroup G] (H : AddSubgroup G) (K : Set X)
    (hK : IsClosed K) (p : G → X) (hp : ∀ x, p x ∈ K ↔ x ∈ H)
    (t : G → X → X) (ht : ∀ x, Continuous (t x)) (htp : ∀ x y, t x (p y) = p (y + x))
    (htK : ∀ x ∈ H, Set.MapsTo (t x) K K) :
    ∃ S : AddSubgroup G, IsClosed (connectedComponentIn K (p 0)) ∧
      _root_.IsConnected (connectedComponentIn K (p 0)) ∧
      ∀ x, p x ∈ connectedComponentIn K (p 0) ↔ x ∈ S := by
  have hz : p 0 ∈ K := (hp 0).mpr H.zero_mem
  have move (x : G) (hx : x ∈ H) (y z : G) (hy : p y ∈ K)
      (h : p z ∈ connectedComponentIn K (p y)) :
      p (z + x) ∈ connectedComponentIn K (p (y + x)) := by
    rw [← htp, ← htp]
    exact connectedComponentIn_mono _ (htK x hx).image_subset
      ((ht x).continuousOn.mapsTo_connectedComponentIn hy h)
  let S : AddSubgroup G := {
    carrier := {x | p x ∈ connectedComponentIn K (p 0)}
    zero_mem' := mem_connectedComponentIn hz
    add_mem' := by
      intro x y hx hy
      have hy' : p y ∈ connectedComponentIn K (p 0) := hy
      have hm := move y ((hp y).mp (connectedComponentIn_subset _ _ hy')) 0 x hz hx
      rw [zero_add, ← connectedComponentIn_eq hy'] at hm
      exact hm
    neg_mem' := by
      intro x hx
      have hx' : p x ∈ connectedComponentIn K (p 0) := hx
      have hpx := connectedComponentIn_subset _ _ hx'
      have hm := move (-x) (H.neg_mem ((hp x).mp hpx)) x 0 hpx
        (by rw [← connectedComponentIn_eq hx']; exact mem_connectedComponentIn hz)
      rw [zero_add, add_neg_cancel] at hm
      exact hm }
  refine ⟨S, ?_, isConnected_connectedComponentIn_iff.mpr hz, fun _ => Iff.rfl⟩
  · apply isClosed_of_closure_subset
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hz))
      (closure_minimal (connectedComponentIn_subset _ _) hK)

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {B C : AbelianVariety k}

def fixedPoint48 (A : AbelianVariety k) (x : A.sections (CMBasePoint k)) : A.obj.left :=
  (show CMBasePoint k ⟶ A.obj from x).left (IsLocalRing.closedPoint k)


theorem closed_kernel_data48 (f : GroundMap B C) :
    ∃ (K : Set B.obj.left) (S : AddSubgroup (B.sections (CMBasePoint k))),
      IsClosed K ∧ (∀ x, fixedPoint48 B x ∈ K ↔ x ∈ (f.app (CMBasePoint k)).ker) ∧
      (∀ x ∈ (f.app (CMBasePoint k)).ker, Set.MapsTo (groupTranslation B x).hom.left K K) ∧
      IsClosed (connectedComponentIn K (fixedPoint48 B 0)) ∧
      _root_.IsConnected (connectedComponentIn K (fixedPoint48 B 0)) ∧
      (∀ x, fixedPoint48 B x ∈ connectedComponentIn K (fixedPoint48 B 0) ↔ x ∈ S) := by
  have : IsProper B.obj.hom := B.proper
  have : IsProper C.obj.hom := C.proper
  have : JacobsonSpace B.obj.left := LocallyOfFiniteType.jacobsonSpace B.obj.hom
  have : AlgebraicGeometry.IsNoetherian B.obj.left := by
    rw [AlgebraicGeometry.isNoetherian_iff]
    exact ⟨LocallyOfFiniteType.isLocallyNoetherian B.obj.hom,
      QuasiCompact.compactSpace_of_compactSpace B.obj.hom⟩
  let K := (isogenyMap f).left ⁻¹' {fixedPoint48 C 0}
  have hK : IsClosed K := by
    let o : CMBasePoint k ⟶ C.obj := (0 : C.sections (CMBasePoint k))
    have hc : IsClosed {fixedPoint48 C 0} :=
      (pointEquivClosedPoint C.obj.hom ⟨o.left, o.w⟩).property
    exact hc.preimage (isogenyMap f).left.continuous
  have hp (x : B.sections (CMBasePoint k)) :
      fixedPoint48 B x ∈ K ↔ x ∈ (f.app (CMBasePoint k)).ker := by
    have e : fixedPoint48 C (f.app (CMBasePoint k) x) = (isogenyMap f).left (fixedPoint48 B x) := by
      rw [isogenyMap_app]
      rfl
    change (isogenyMap f).left (fixedPoint48 B x) = fixedPoint48 C 0 ↔ f.app (CMBasePoint k) x = 0
    rw [← e]
    refine ⟨fun h => ?_, congrArg (fixedPoint48 C)⟩
    let u : CMBasePoint k ⟶ C.obj := f.app (CMBasePoint k) x
    let o : CMBasePoint k ⟶ C.obj := (0 : C.sections (CMBasePoint k))
    change u = o
    ext1
    exact ext_of_apply_closedPoint_eq C.obj.hom u.w o.w h
  let t (x : B.sections (CMBasePoint k)) := (groupTranslation B x).hom.left
  have htp (x y : B.sections (CMBasePoint k)) :
      t x (fixedPoint48 B y) = fixedPoint48 B (y + x) := by
    exact congrArg (fun u : CMBasePoint k ⟶ B.obj => u.left (IsLocalRing.closedPoint k))
      (groupTranslation_apply B x y)
  have htK (x : B.sections (CMBasePoint k)) (hx : x ∈ (f.app (CMBasePoint k)).ker) :
      Set.MapsTo (t x) K K := by
    intro z hz
    by_contra hn
    have hne : (K ∩ (t x ⁻¹' K)ᶜ).Nonempty := ⟨z, hz, hn⟩
    obtain ⟨w, ⟨hw, hw'⟩, hc⟩ := nonempty_inter_closedPoints hne
      (hK.isLocallyClosed.inter (hK.preimage (t x).continuous).isOpen_compl.isLocallyClosed)
    let y : B.sections (CMBasePoint k) := Over.homMk (pointOfClosedPoint B.obj.hom w hc)
      (pointOfClosedPoint_comp B.obj.hom w hc)
    have ey : fixedPoint48 B y = w :=
      pointOfClosedPoint_apply B.obj.hom w hc (IsLocalRing.closedPoint k)
    apply hw'
    change t x w ∈ K
    rw [← ey, htp, hp]
    exact (f.app (CMBasePoint k)).ker.add_mem ((hp y).mp (ey.symm ▸ hw)) hx
  obtain ⟨S,hc,hconn,hmem⟩ := component_subgroup48 (f.app (CMBasePoint k)).ker K hK
    (fixedPoint48 B) hp (fun x => t x) (fun x => (t x).continuous) htp htK
  exact ⟨K,S,hK,hp,htK,hc,hconn,hmem⟩

#print axioms closed_kernel_data48
end Q473Plus.Lie.Grid.Model
