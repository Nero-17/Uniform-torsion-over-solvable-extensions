import MarkingFixedBasisNative117
open Topology
namespace Q473Plus.Cad

theorem stage_basis117 {Δ : Type} [Group Δ] [TopologicalSpace Δ]
    (tower : ℕ → Subgroup Δ) (b : ℕ) [CompactSpace (tower b)]
    (U₀ : ℕ → Subgroup Δ) (downU : Antitone U₀)
    (openU : ∀ n, IsOpen (U₀ n : Set Δ))
    (closedU : ∀ n, IsClosed (U₀ n : Set Δ))
    (sepU : ∀ x : Δ, (∀ n, x ∈ U₀ n) → x = 1) :
    ∀ V ∈ 𝓝 (1 : tower b), ∃ A : Subgroup (tower b),
      IsOpen (A : Set (tower b)) ∧ (A : Set (tower b)) ⊆ V := by
  refine fixed_basis117 (fun n => (U₀ n).comap (tower b).subtype) ?_ ?_ ?_ ?_
  · intro i j hij x hx
    exact downU hij (show x.val ∈ U₀ j from hx)
  · intro n
    exact (openU n).preimage (continuous_subtype_val : Continuous (fun x : tower b => x.val))
  · intro n
    exact (closedU n).preimage (continuous_subtype_val : Continuous (fun x : tower b => x.val))
  · intro x hx
    apply Subtype.ext
    exact sepU x.val (fun n => hx n)

#print axioms stage_basis117
end Q473Plus.Cad
