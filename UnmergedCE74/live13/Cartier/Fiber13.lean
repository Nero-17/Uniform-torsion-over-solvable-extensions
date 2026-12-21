import FiberAvoid11
import Support12

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Cartier473

theorem fiber_cover13 {X S : Scheme.{0}} (p : X ⟶ S) (x : X) :
    ∃ s : S, ∃ z : p.fiber s, p.fiberι s z = x := by
  refine ⟨p x, ?_⟩
  change x ∈ Set.range (p.fiberι (p x))
  rw [p.range_fiberι]
  exact rfl

theorem fiber_avoids13 {X S : Scheme.{0}} (p : X ⟶ S) (H : X.IdealSheafData)
    (fin : (irreducibleComponents X).Finite)
    (ha : ∀ s : S, ∀ C ∈ irreducibleComponents (p.fiber s),
      ¬ C ⊆ ((H.comap (p.fiberι s)).support : Set (p.fiber s))) :
    ∀ C ∈ irreducibleComponents X, ¬ C ⊆ (H.support : Set X) := by
  apply real_dense_avoids fin H
  intro x
  rw [mem_closure_iff]
  intro V hv hx
  obtain ⟨s,z,rfl⟩ := fiber_cover13 p x
  have hd := dense_off_support (p.fiber s) (H.comap (p.fiberι s)) (ha s)
  rw [comap_support12] at hd
  obtain ⟨w,hw,hn⟩ := hd.inter_open_nonempty _ (hv.preimage (p.fiberι s).continuous) ⟨z,hx⟩
  exact ⟨p.fiberι s w,hw,hn⟩

end Cartier473
