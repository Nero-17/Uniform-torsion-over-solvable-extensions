import Double
import Iterate

namespace Q473

variable {R A G : Type*} [CommRing R] [Ring A] [Algebra R A] [Group G]
    (ρ : G →* A) (p : R)

def congruenceDepth (r : ℕ) : Subgroup G where
  carrier := {x | ∃ a : A, ρ x - 1 = p ^ r • a}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a * ρ y + b, ?_⟩
    rw [map_mul, smul_add, ← smul_mul_assoc, ← ha, ← hb]
    noncomm_ring
  inv_mem' := by
    intro x hx
    obtain ⟨a, ha⟩ := hx
    refine ⟨-(a * ρ x⁻¹), ?_⟩
    rw [smul_neg, ← smul_mul_assoc, ← ha, sub_mul, ← map_mul,
      mul_inv_cancel, map_one, one_mul, neg_sub]

variable [TopologicalSpace G] [TopologicalSpace A] [IsTopologicalRing A]
    [CompactSpace A] [T2Space A]

theorem congruenceDepth_closed (hρ : Continuous ρ) (r : ℕ) :
    IsClosed (congruenceDepth ρ p r : Set G) := by
  have hc : Continuous (fun a : A => p ^ r • a) := by
    simp only [Algebra.smul_def]
    exact continuous_const.mul continuous_id
  have he : (congruenceDepth ρ p r : Set G) =
      (fun x : G => ρ x - 1) ⁻¹' Set.range (fun a : A => p ^ r • a) := by
    ext x
    change (∃ a : A, ρ x - 1 = p ^ r • a) ↔ ∃ a : A, p ^ r • a = ρ x - 1
    exact exists_congr fun _ => eq_comm
  rw [he]
  exact (isCompact_range hc).isClosed.preimage (hρ.sub continuous_const)

theorem closedDerivedIterate_congruence [IsTopologicalGroup G]
    (hρ : Continuous ρ) (U : Subgroup G) (r : ℕ)
    (initial : U ≤ congruenceDepth ρ p r) (h : ℕ) :
    closedDerivedIterate U h ≤ congruenceDepth ρ p (r * 2 ^ h) := by
  refine closedDerivedIterate_le U (congruenceDepth ρ p)
    (congruenceDepth_closed ρ p hρ) ?_ r initial h
  intro n x hx y hy
  rw [← mul_two]
  exact commutator_depth_double ρ p n x y hx hy

end Q473
-- Uses closedDerivedIterate_le from Iterate and commutator_depth_double from Double.
-- The closure step uses the subgroup inclusion before its closedness proof.
