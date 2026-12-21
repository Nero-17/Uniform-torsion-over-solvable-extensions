import K12

namespace Q473Plus.Audit.P02

variable {G : Type*} [Group G] [TopologicalSpace G] {r m : ℕ}
variable [TopologicalSpace (Equiv.Perm (Fin m))] [T2Space (Equiv.Perm (Fin m))]

theorem perm_eq (s : Fin r → G)
    (hd : Dense (Subgroup.closure (Set.range s) : Set G))
    (ρ τ : G →* Equiv.Perm (Fin m)) (hρ : Continuous ρ) (hτ : Continuous τ)
    (agree : ∀ j x, ρ (s j) x = τ (s j) x) : ρ = τ := by
  let C := {f : G →* Equiv.Perm (Fin m) // Continuous f}
  have inj := K12.generator_injective s hd (fun f : C => f.val)
    (fun f => f.property) Subtype.val_injective
  have h : (⟨ρ, hρ⟩ : C) = (⟨τ, hτ⟩ : C) := by
    apply inj
    funext j
    exact Equiv.ext (agree j)
  exact congrArg (fun f : C => f.val) h

theorem based_subgroups_eq (s : Fin r → G)
    (hd : Dense (Subgroup.closure (Set.range s) : Set G))
    (ρ τ : G →* Equiv.Perm (Fin m)) (hρ : Continuous ρ) (hτ : Continuous τ)
    (agree : ∀ j x, ρ (s j) x = τ (s j) x)
    (base : Fin m) (H J : Subgroup G)
    (hH : ∀ g, g ∈ H ↔ ρ g base = base)
    (hJ : ∀ g, g ∈ J ↔ τ g base = base) : H = J := by
  have e := perm_eq s hd ρ τ hρ hτ agree
  ext g
  rw [hH, hJ, e]

end Q473Plus.Audit.P02
