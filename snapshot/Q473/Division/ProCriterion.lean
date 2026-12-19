import Mathlib
import Q473.Division.Cofinal
import Q473.Division.Tower

/-! # Finite quotients of a compact division tower -/

namespace Q473.Division

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G]
    {U : Type*} [CommGroup U] {T : ℕ → Type v}

/-- Every finite continuous quotient of the action over H is a p-group.
An open kernel expresses continuity to a discrete finite target. -/
def ProPOver (p : ℕ) (H N : Subgroup G) : Prop :=
  ∀ (B : Type v) [Group B] [Finite B] (π : H →* B),
    IsOpen (π.ker : Set H) → N.subgroupOf H ≤ π.ker → IsPGroup p π.range

/-- The compactness step from finite division layers to every finite quotient. -/
theorem proPOver_iff_levels {p : ℕ} (χ : G →* U) (ρ : ∀ n, G →* Equiv.Perm (T n))
    [∀ n, Finite (T n)] [CompactSpace χ.ker]
    (hanti : Antitone (fun n => (ρ n).ker))
    (hopen : ∀ n, IsOpen ((ρ n).ker : Set G))
    (hclosed : ∀ n, IsClosed ((ρ n).ker : Set G)) :
    ProPOver.{u,v} p χ.ker (divisionKernel ρ) ↔ LevelProP p χ ρ := by
  have hmap (n : ℕ) : (χ.ker.map (ρ n)) = ((ρ n).comp χ.ker.subtype).range := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  constructor
  · intro h n
    rw [hmap]
    refine h _ _ ((hopen n).preimage continuous_subtype_val) ?_
    intro s hs
    exact (iInf_le (fun m => (ρ m).ker) n : divisionKernel ρ ≤ (ρ n).ker) hs
  · intro h B _ _ π hπ hker
    have hle : (⨅ n, ((ρ n).comp χ.ker.subtype).ker) ≤ π.ker := by
      intro s hs
      apply hker
      change (s : G) ∈ ⨅ n, (ρ n).ker
      exact Subgroup.mem_iInf.mpr (fun n => Subgroup.mem_iInf.mp hs n)
    obtain ⟨n, hn⟩ := exists_level_le_open (fun n => ((ρ n).comp χ.ker.subtype).ker)
      (fun _ _ hij _ hx => hanti hij hx)
      (fun i => (hclosed i).preimage continuous_subtype_val)
      π.ker hπ hle
    have himage := h n
    rw [hmap] at himage
    have htop : IsPGroup p ((⊤ : Subgroup χ.ker).map ((ρ n).comp χ.ker.subtype)) := by
      rw [Subgroup.map_top]
      exact himage
    have hp := pgroup_of_kernel_le ⊤ _ π hn htop
    rwa [Subgroup.map_top] at hp

end Q473.Division
