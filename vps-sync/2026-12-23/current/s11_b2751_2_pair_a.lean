import Mathlib

namespace Q473.CE74.Fibre2751
open Set

variable {G : Type*} [Group G] [TopologicalSpace G] [T1Space G]

/-- Only individual orbit maps need be continuous. This works for the
Zariski topology on closed points without a product-topology assumption. -/
theorem centralizes (Γ : Subgroup G) (N : Subgroup Γ) [N.Normal] [Finite N]
    (orbit : ∀ x : G, Continuous (fun g : G => g * x * g⁻¹))
    {S : Set G} (hS : IsPreconnected S) (h1 : (1 : G) ∈ S)
    (hs : S ⊆ closure (Γ : Set G)) {g : G} (hg : g ∈ S) (x : N) :
    g * (x.val : G) * g⁻¹ = (x.val : G) := by
  let F : Set G := Set.range (fun y : N => (y.val : G))
  have hf : F.Finite := Set.finite_range _
  let f := fun a : G => a * (x.val : G) * a⁻¹
  have hc : Continuous f := orbit _
  have hin : (Γ : Set G) ⊆ f ⁻¹' F := by
    intro a ha
    let t : Γ := ⟨a, ha⟩
    have ht : t * x.val * t⁻¹ ∈ N :=
      Subgroup.Normal.conj_mem x.val x.property t
    exact ⟨⟨_, ht⟩, rfl⟩
  have hall : S ⊆ f ⁻¹' F := hs.trans (closure_minimal hin (hf.isClosed.preimage hc))
  let A : Set G := F \ {(x.val : G)}
  have hA : IsClosed A := (hf.subset Set.sdiff_subset).isClosed
  have hone : f 1 = (x.val : G) := by simp [f]
  by_contra ne
  have cover : S ⊆ (f ⁻¹' Aᶜ) ∪ (f ⁻¹' ({(x.val : G)} : Set G)ᶜ) := by
    intro a _
    by_cases h : f a = (x.val : G)
    · exact Or.inl (fun ha => ha.2 h)
    · exact Or.inr h
  have left : (S ∩ (f ⁻¹' Aᶜ)).Nonempty := ⟨1,h1,fun ha => ha.2 hone⟩
  have right : (S ∩ (f ⁻¹' ({(x.val : G)} : Set G)ᶜ)).Nonempty := ⟨g,hg,ne⟩
  obtain ⟨a,ha,hu,hv⟩ := hS _ _ (hA.isOpen_compl.preimage hc)
    (isClosed_singleton.isOpen_compl.preimage hc) cover left right
  exact hu ⟨hall ha,hv⟩

theorem dense_identity_component (Γ : Subgroup G) (N : Subgroup Γ) [N.Normal] [Finite N]
    (orbit : ∀ x : G, Continuous (fun g : G => g * x * g⁻¹))
    (hd : Dense (Γ : Set G)) {g : G} (hg : g ∈ connectedComponent (1 : G)) (x : N) :
    g * (x.val : G) * g⁻¹ = (x.val : G) :=
  centralizes Γ N orbit isPreconnected_connectedComponent mem_connectedComponent
    (fun a _ => hd a) hg x

end Q473.CE74.Fibre2751
