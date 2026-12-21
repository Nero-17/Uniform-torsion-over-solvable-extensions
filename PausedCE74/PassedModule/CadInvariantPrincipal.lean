import CadDescendedPrincipal
open Set
namespace Q473Plus.Cad

theorem invariant_principal_from_lifts {B R k C X J : Type}
    [CommRing B] [CommRing R] [IsDomain R] [Field k] [TopologicalSpace C]
    [Group J] [Fintype J] (σ : J →* (R ≃+* R)) (ι : B →+* R)
    (fixed : ∀ b g, σ g (ι b) = ι b)
    (invariants : ∀ r, (∀ g, σ g r = r) → ∃ b, ι b = r)
    (pt : X → C) (Z U : Set C) (base : ↥(pt ⁻¹' (Z ∩ U)) → R →+* k)
    (lift : C → R →+* k)
    (orbit : ∀ x, ∃ g : J, base x = (lift (pt x.val)).comp (σ g).toRingHom)
    (down : ∀ b : B, b ≠ 0 → ∃ V : Set C, IsOpen V ∧ (Z ∩ V).Nonempty ∧
      ∀ x, pt x ∈ Z ∩ V → ∃ _h : pt x ∈ Z ∩ U, lift (pt x) (ι b) ≠ 0) :
    ∀ r : R, r ≠ 0 → ∃ V : Set C, IsOpen V ∧ (Z ∩ V).Nonempty ∧
      ∀ x, pt x ∈ Z ∩ V → ∃ h : pt x ∈ Z ∩ U, base ⟨x,h⟩ r ≠ 0 := by
  classical
  refine principal_of_descended_product pt Z U base (fun z => (lift z).comp ι)
    ι ?_ down (1 : J) (fun g => σ g) (fun r => by rw [map_one]; rfl) ?_
  · intro x b
    obtain ⟨g,hg⟩ := orbit x
    rw [hg]
    change lift (pt x.val) (σ g (ι b)) = lift (pt x.val) (ι b)
    rw [fixed]
  · intro r
    apply invariants
    intro g
    rw [map_prod]
    refine Finset.prod_bij (fun i _ => g * i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i _ j _ h
      exact mul_left_cancel h
    · intro j _
      exact ⟨g⁻¹ * j, Finset.mem_univ _, mul_inv_cancel_left g j⟩
    · intro i _
      rw [map_mul]
      rfl

end Q473Plus.Cad
