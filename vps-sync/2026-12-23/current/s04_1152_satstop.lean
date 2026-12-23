import Mathlib

namespace Q473.SatStop1152
variable {R : Type*} [CommRing R] (I : Ideal R) (f : R)

/-- The ideal I : f^n. -/
def stage (n : ℕ) : Ideal R where
  carrier := {x | f^n * x ∈ I}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change f^n * (x+y) ∈ I
    rw [mul_add]
    exact I.add_mem hx hy
  smul_mem' := by
    intro a x hx
    change f^n * (a*x) ∈ I
    rw [mul_left_comm]
    exact I.mul_mem_left a hx

theorem step (n : ℕ) (x : R) :
    x ∈ stage I f (n+1) ↔ f*x ∈ stage I f n := by
  change f^(n+1)*x ∈ I ↔ f^n*(f*x) ∈ I
  rw [pow_succ, mul_assoc]

theorem rising : Monotone (stage I f) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact (step I f n x).mpr ((stage I f n).mul_mem_left f hx)

/-- Saturation by the powers of f. -/
def sat : Ideal R where
  carrier := {x | ∃ n, x ∈ stage I f n}
  zero_mem' := ⟨0, (stage I f 0).zero_mem⟩
  add_mem' := by
    rintro x y ⟨n, hx⟩ ⟨m, hy⟩
    exact ⟨max n m, (stage I f (max n m)).add_mem
      (rising I f (le_max_left n m) hx) (rising I f (le_max_right n m) hy)⟩
  smul_mem' := by
    rintro a x ⟨n, hx⟩
    exact ⟨n, (stage I f n).smul_mem a hx⟩

theorem intoSat (n : ℕ) : stage I f n ≤ sat I f := fun _ hx => ⟨n,hx⟩

theorem after_eq (n : ℕ) (h : stage I f n = stage I f (n+1)) :
    ∀ m ≥ n, stage I f m = sat I f := by
  have bound : ∀ k, stage I f k ≤ stage I f n := by
    intro k
    induction k with
    | zero => exact rising I f (Nat.zero_le n)
    | succ k ih =>
      intro x hx
      have hx' := (step I f n x).mpr (ih ((step I f k x).mp hx))
      rwa [← h] at hx'
  intro m hm
  apply le_antisymm (intoSat I f m)
  rintro x ⟨k,hx⟩
  exact rising I f hm (bound k hx)

theorem eventual [IsNoetherianRing R] :
    ∃ n, ∀ m ≥ n, stage I f m = sat I f := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (sat I f)
  have finiteBound (t : Finset R) (ht : ∀ x ∈ t, x ∈ sat I f) :
      ∃ n, ∀ x ∈ t, x ∈ stage I f n := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a t ha ih =>
      obtain ⟨k,hk⟩ := ht a (Finset.mem_insert_self a t)
      obtain ⟨l,hl⟩ := ih (fun x hx => ht x (Finset.mem_insert_of_mem hx))
      refine ⟨max k l, ?_⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact rising I f (le_max_left k l) hk
      · exact rising I f (le_max_right k l) (hl x hx)
  obtain ⟨n,hn⟩ := finiteBound s (by
    intro x hx
    rw [← hs]
    exact Submodule.subset_span hx)
  refine ⟨n, fun m hm => le_antisymm (intoSat I f m) ?_⟩
  rw [← hs]
  exact Submodule.span_le.mpr fun x hx => rising I f hm (hn x hx)

theorem first [IsNoetherianRing R] :
    ∃ n, stage I f n = stage I f (n+1) ∧
      (∀ k < n, stage I f k ≠ stage I f (k+1)) ∧
      ∀ m ≥ n, stage I f m = sat I f := by
  classical
  have ex : ∃ n, stage I f n = stage I f (n+1) := by
    obtain ⟨n,hn⟩ := eventual I f
    exact ⟨n, (hn n le_rfl).trans (hn (n+1) (Nat.le_succ n)).symm⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ hk => Nat.find_min ex hk,
    after_eq I f _ (Nat.find_spec ex)⟩
end Q473.SatStop1152
