import Mathlib

namespace Q473.ClosedIter2371

variable {R G : Type*} [Ring R] [Group G]

def deep (s : ℕ) (u : R) : Prop := ∃ a : R, u = 1 + (2:R)^s * a

theorem diff (s : ℕ) (u v : R) (hu : deep s u) (hv : deep s v) :
    ∃ b : R, u*v-v*u = (2:R)^(2*s)*b := by
  obtain ⟨a, rfl⟩ := hu
  obtain ⟨b, rfl⟩ := hv
  refine ⟨a*b-b*a, ?_⟩
  let p := (2:R)^s
  have swap (x : R) : x*p = p*x := by
    have h : Commute x (2:R) := by
      simpa using (Nat.cast_commute 2 x).symm
    exact (h.pow_right s).eq
  have prod (x y : R) : p*x*(p*y) = p*p*(x*y) := by
    rw [mul_assoc, ← mul_assoc x, swap x]
    simp only [mul_assoc]
  rw [two_mul, pow_add]
  change (1+p*a)*(1+p*b)-(1+p*b)*(1+p*a) = p*p*(a*b-b*a)
  simp only [add_mul, mul_add, mul_one, one_mul, prod, mul_sub]
  abel

theorem comm (ρ : G →* R) (s : ℕ) (u v : G)
    (hu : deep s (ρ u)) (hv : deep s (ρ v)) :
    deep (2*s) (ρ (u*v*u⁻¹*v⁻¹)) := by
  obtain ⟨b, hb⟩ := diff s _ _ hu hv
  refine ⟨b * ρ (u⁻¹*v⁻¹), ?_⟩
  have cancel : ρ v * ρ u * ρ (u⁻¹*v⁻¹) = 1 := by
    rw [← map_mul, ← map_mul]
    simp [mul_assoc]
  rw [mul_assoc (u*v), map_mul, map_mul ρ u v, ← mul_assoc, ← hb, sub_mul, cancel]
  abel

variable [TopologicalSpace G]

def level (ρ : G →* R) (s : ℕ) : Subgroup G where
  carrier := {x | deep s (ρ x)}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    intro x y hx hy
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a * ρ y + b, ?_⟩
    rw [map_mul, ha, add_mul, one_mul, mul_add, ← mul_assoc, hb]
    abel
  inv_mem' := by
    intro x hx
    obtain ⟨a, ha⟩ := hx
    refine ⟨-(a * ρ x⁻¹), ?_⟩
    have e : ρ x * ρ x⁻¹ = 1 := by rw [← map_mul]; simp
    rw [ha, add_mul, one_mul, mul_assoc] at e
    rw [mul_neg, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq e

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]

theorem level_closed (ρ : G →* R) (hc : Continuous ρ) (s : ℕ) :
    IsClosed (level ρ s : Set G) := by
  have h : Continuous (fun a : R => 1 + (2:R)^s * a) := by fun_prop
  have eq : (level ρ s : Set G) = ρ ⁻¹' Set.range (fun a : R => 1 + (2:R)^s * a) := by
    ext x
    change (∃ a : R, ρ x = 1 + (2:R)^s * a) ↔ ∃ a : R, 1 + (2:R)^s * a = ρ x
    exact exists_congr fun _ => eq_comm
  rw [eq]
  exact (isCompact_range h).isClosed.preimage hc

open scoped commutatorElement
variable [IsTopologicalGroup G]

def tower (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ℕ → Subgroup G
  | 0 => ⊤
  | n + 1 => (⁅tower G n, tower G n⁆ : Subgroup G).topologicalClosure

theorem closed_iter (ρ : G →* R) (hc : Continuous ρ)
    (h₀ : ∀ x, deep 1 (ρ x)) (h : ℕ) :
    ∀ x ∈ tower G h, deep (2^h) (ρ x) := by
  induction h with
  | zero =>
    intro x _
    exact h₀ x
  | succ n ih =>
    rw [tower, pow_succ']
    change (⁅tower G n, tower G n⁆ : Subgroup G).topologicalClosure ≤ level ρ (2 * 2^n)
    refine Subgroup.topologicalClosure_minimal _ ?_ (level_closed ρ hc _)
    apply Subgroup.commutator_le.mpr
    intro x hx y hy
    exact comm ρ _ x y (ih x hx) (ih y hy)

end Q473.ClosedIter2371
