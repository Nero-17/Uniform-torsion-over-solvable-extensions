import Mathlib

namespace Q473.CE74.FiniteActions2925

variable {G : Type*} [Group G] [TopologicalSpace G]
  (S : Finset G) (gen : Dense (Subgroup.closure (S : Set G) : Set G))

local instance permTopology (n : ℕ) : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥
local instance permDiscrete (n : ℕ) : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩

abbrev Rep (G : Type*) [Group G] [TopologicalSpace G] (n : ℕ) :=
  {f : G →* Equiv.Perm (Fin n) // Continuous f}

include gen in
theorem determined (n : ℕ) :
    Function.Injective (fun f : Rep G n => fun s : S => f.val s.val) := by
  intro f g h
  let H : Subgroup G :=
    { carrier := {x | f.val x = g.val x}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb
        change f.val a = g.val a at ha
        change f.val b = g.val b at hb
        change f.val (a*b) = g.val (a*b)
        rw [map_mul, map_mul, ha, hb]
      inv_mem' := by
        intro a ha
        change f.val a = g.val a at ha
        change f.val a⁻¹ = g.val a⁻¹
        rw [map_inv, map_inv, ha] }
  have le : Subgroup.closure (S : Set G) ≤ H := by
    rw [Subgroup.closure_le]; intro x hx; exact congrFun h ⟨x, hx⟩
  have hc : IsClosed (H : Set G) := isClosed_eq f.property g.property
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  exact closure_minimal (show (Subgroup.closure (S : Set G) : Set G) ⊆ H from le)
    hc (gen x)

include gen in
theorem finite_stabilizers (N : ℕ) :
    Set.Finite {U : Set G | ∃ n ≤ N, ∃ f : Rep G n, ∃ i : Fin n,
      U = {x | f.val x i = i}} := by
  classical
  letI inst (n : ℕ) : Finite (Rep G n) :=
    Finite.of_injective _ (determined S gen n)
  let W := Σ n : Fin (N+1), Rep G n.val × Fin n.val
  let F : W → Set G := fun z => {x | z.2.1.val x z.2.2 = z.2.2}
  apply (Set.finite_range F).subset
  rintro U ⟨n, hn, f, i, rfl⟩
  exact ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, f, i⟩, rfl⟩

end Q473.CE74.FiniteActions2925