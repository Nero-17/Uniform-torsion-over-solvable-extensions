import CadGeometricPrincipal
open Set
namespace Q473Plus.Cad

theorem principal_of_continuous_geometric_evaluation {C X R k : Type}
    [TopologicalSpace C] [CommRing R] [Field k] [TopologicalSpace k] [T1Space k]
    (pt : X → C) (Z U : Set C) (op : IsOpen U)
    (ev : ↥(Z ∩ U) → R →+* k)
    (base : ↥(pt ⁻¹' (Z ∩ U)) → R →+* k)
    (agree : ∀ x r, base x r = ev ⟨pt x.val,x.property⟩ r)
    (sep : ∀ r : R, (∀ z, ev z r = 0) → r = 0)
    (cont : ∀ r : R, Continuous (fun z => ev z r)) :
    ∀ r : R, r ≠ 0 → ∃ V : Set C, IsOpen V ∧ (Z ∩ V).Nonempty ∧
      ∀ x, pt x ∈ Z ∩ V → ∃ h : pt x ∈ Z ∩ U, base ⟨x,h⟩ r ≠ 0 := by
  apply principal_of_geometric_separation pt Z U op ev base agree sep
  intro r
  exact (show IsClosed ({0} : Set k) from isClosed_singleton).preimage (cont r)

end Q473Plus.Cad
