import CadAffinePrincipalData

open Set
namespace Q473Plus.Cad

theorem principal_of_descended_product {B R k C X J : Type}
    [CommRing B] [CommRing R] [Field k] [TopologicalSpace C] [Fintype J]
    (pt : X → C) (Z U : Set C) (base : ↥(pt ⁻¹' (Z ∩ U)) → R →+* k)
    (ev : C → B →+* k) (ι : B →+* R)
    (agree : ∀ x b, base x (ι b) = ev (pt x.val) b)
    (down : ∀ b : B, b ≠ 0 → ∃ V : Set C, IsOpen V ∧ (Z ∩ V).Nonempty ∧
      ∀ x, pt x ∈ Z ∩ V → ∃ _h : pt x ∈ Z ∩ U, ev (pt x) b ≠ 0)
    (j : J) (action : J → R ≃+* R) (unit : ∀ r, action j r = r)
    [IsDomain R] (descend : ∀ r : R, ∃ b, ι b = ∏ i, action i r) :
    ∀ r : R, r ≠ 0 → ∃ V : Set C, IsOpen V ∧ (Z ∩ V).Nonempty ∧
      ∀ x, pt x ∈ Z ∩ V → ∃ h : pt x ∈ Z ∩ U, base ⟨x,h⟩ r ≠ 0 := by
  classical
  intro r hr
  obtain ⟨b,hb⟩ := descend r
  have nz : b ≠ 0 := by
    intro h
    have hn : (∏ i, action i r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => fun h => hr ((action i).injective (h.trans (map_zero (action i)).symm))
    exact hn (hb.symm.trans (by rw [h,map_zero]))
  obtain ⟨V,op,ne,good⟩ := down b nz
  refine ⟨V,op,ne,?_⟩
  intro x hx
  obtain ⟨h,hn⟩ := good x hx
  refine ⟨h,?_⟩
  have nonzero : base ⟨x,h⟩ (ι b) ≠ 0 := by rw [agree]; exact hn
  rw [hb,map_prod] at nonzero
  have factor := Finset.prod_ne_zero_iff.mp nonzero j (Finset.mem_univ j)
  rw [unit] at factor
  exact factor

end Q473Plus.Cad
