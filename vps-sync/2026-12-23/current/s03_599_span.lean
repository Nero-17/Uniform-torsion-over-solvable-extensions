import Mathlib

namespace Q473.Cyclic599
open Submodule
variable {p : ℕ} [Fact p.Prime] {V : Type} [LieRing V]
  [LieAlgebra ℤ_[p] V]

private theorem extendLeft (S : Set V) (D : Submodule ℤ_[p] V) (y : V)
    (h : ∀ x ∈ S, ⁅x, y⁆ ∈ D) :
    ∀ x ∈ span ℤ_[p] S, ⁅x, y⁆ ∈ D := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [zero_lie]; exact D.zero_mem
  | add x z _ _ hx hz => rw [add_lie]; exact D.add_mem hx hz
  | smul c x _ hx => rw [smul_lie c x y]; exact D.smul_mem c hx

/-- Applies in particular to the traceless matrices over Q_p. No division
by two or linear independence of the cyclic brackets is required. -/
theorem cyclic_span (a b c : V) :
    let M := span ℤ_[p] ({a,b,c} : Set V)
    span ℤ_[p] {z : V | ∃ x ∈ M, ∃ y ∈ M, ⁅x,y⁆ = z} =
      span ℤ_[p] ({⁅b,c⁆, ⁅c,a⁆, ⁅a,b⁆} : Set V) := by
  intro M
  let D := span ℤ_[p] ({⁅b,c⁆, ⁅c,a⁆, ⁅a,b⁆} : Set V)
  have flip (x y : V) (h : ⁅x,y⁆ ∈ D) : ⁅y,x⁆ ∈ D := by
    rw [← lie_skew]
    exact D.neg_mem h
  have bc : ⁅b,c⁆ ∈ D := subset_span (by simp)
  have ca : ⁅c,a⁆ ∈ D := subset_span (by simp)
  have ab : ⁅a,b⁆ ∈ D := subset_span (by simp)
  have gen : ∀ x ∈ ({a,b,c} : Set V), ∀ y ∈ ({a,b,c} : Set V), ⁅x,y⁆ ∈ D := by
    intro x hx y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact bc | exact ca | exact ab | exact flip _ _ bc |
        exact flip _ _ ca | exact flip _ _ ab | rw [lie_self]; exact D.zero_mem
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine extendLeft {a,b,c} D y ?_ x hx
    intro u hu
    exact flip y u (extendLeft {a,b,c} D u (fun v hv => gen v hv u hu) y hy)
  · have ha : a ∈ M := subset_span (by simp)
    have hb : b ∈ M := subset_span (by simp)
    have hc : c ∈ M := subset_span (by simp)
    apply span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact subset_span ⟨b,hb,c,hc,rfl⟩
    · exact subset_span ⟨c,hc,a,ha,rfl⟩
    · exact subset_span ⟨a,ha,b,hb,rfl⟩

end Q473.Cyclic599
