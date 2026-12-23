import Mathlib

namespace Q473.CE74.DominantDensity2915

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {U S : Set X} {f : U → Y}

theorem dense_domain_image (hU : IsOpen U) (hS : Dense S)
    (hf : Continuous f) (hd : DenseRange f) :
    Dense (f '' {x : U | (x : X) ∈ S}) := by
  rw [dense_iff_inter_open] at hS ⊢
  intro V hV hne
  have hR : Dense (Set.range f) := hd
  obtain ⟨_,hy,⟨u,rfl⟩⟩ := (dense_iff_inter_open.mp hR) V hV hne
  have ho : IsOpen (Subtype.val '' (f ⁻¹' V) : Set X) :=
    hU.isOpenMap_subtype_val _ (hV.preimage hf)
  obtain ⟨_,⟨v,hv,rfl⟩,hs⟩ := hS _ ho ⟨u.val, u, hy, rfl⟩
  exact ⟨f v,hv,v,hs,rfl⟩

theorem rational_closed_contradiction (hU : IsOpen U) (hS : Dense S)
    (hf : Continuous f) (hd : DenseRange f) {T Z : Set Y}
    (rational : ∀ x : U, (x : X) ∈ S → f x ∈ T)
    (bound : T ⊆ Z) (closed : IsClosed Z) (proper : Z ≠ Set.univ) : False := by
  have h := dense_domain_image hU hS hf hd
  have incl : f '' {x : U | (x : X) ∈ S} ⊆ Z := by
    rintro _ ⟨x,hx,rfl⟩
    exact bound (rational x hx)
  exact proper (Set.eq_univ_of_forall fun y => closure_minimal incl closed (h y))

#print axioms dense_domain_image
#print axioms rational_closed_contradiction
end Q473.CE74.DominantDensity2915
