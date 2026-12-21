import Q473Plus.Cad.BettiCharts
open Set
namespace Q473Plus.Cad

theorem principal_of_geometric_separation {C X R k : Type}
    [TopologicalSpace C] [CommRing R] [Field k]
    (pt : X → C) (Z U : Set C) (op : IsOpen U)
    (ev : ↥(Z ∩ U) → R →+* k)
    (base : ↥(pt ⁻¹' (Z ∩ U)) → R →+* k)
    (agree : ∀ x r, base x r = ev ⟨pt x.val,x.property⟩ r)
    (sep : ∀ r : R, (∀ z, ev z r = 0) → r = 0)
    (closed : ∀ r : R, IsClosed {z | ev z r = 0}) :
    ∀ r : R, r ≠ 0 → ∃ V : Set C, IsOpen V ∧ (Z ∩ V).Nonempty ∧
      ∀ x, pt x ∈ Z ∩ V → ∃ h : pt x ∈ Z ∩ U, base ⟨x,h⟩ r ≠ 0 := by
  intro r hr
  obtain ⟨W,hw,eq⟩ := isOpen_induced_iff.mp (closed r).isOpen_compl
  have mem (z : ↥(Z ∩ U)) : z.val ∈ W ↔ ev z r ≠ 0 := by
    change z ∈ Subtype.val ⁻¹' W ↔ _
    rw [eq]
    rfl
  refine ⟨U ∩ W,op.inter hw,?_,?_⟩
  · by_contra empty
    apply hr
    apply sep r
    intro z
    by_contra nz
    exact empty ⟨z.val,z.property.1,z.property.2,(mem z).mpr nz⟩
  · intro x hx
    have h : pt x ∈ Z ∩ U := ⟨hx.1,hx.2.1⟩
    refine ⟨h,?_⟩
    rw [agree]
    exact (mem ⟨pt x,h⟩).mp hx.2.2

end Q473Plus.Cad
