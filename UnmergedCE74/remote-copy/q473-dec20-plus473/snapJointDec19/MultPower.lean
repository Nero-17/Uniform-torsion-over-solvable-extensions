import Mathlib

namespace MultPower

variable {R S : Type*} [CommRing R] [CommRing S]

def generators (l : List R) : ℕ → List R
  | 0 => [1]
  | n + 1 => (generators l n).flatMap fun a => l.map fun b => a * b

theorem span_generators (l : List R) (n : ℕ) :
    Ideal.span {x | x ∈ generators l n} = (Ideal.span {x | x ∈ l}) ^ n := by
  induction n with
  | zero => simp [generators, Ideal.one_eq_top]
  | succ n ih =>
    rw [pow_succ, ← ih]
    apply le_antisymm
    · apply Ideal.span_le.mpr
      intro x hx
      change x ∈ (generators l n).flatMap (fun a => l.map fun b => a * b) at hx
      obtain ⟨a, ha, hprod⟩ := List.mem_flatMap.mp hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hprod
      exact Ideal.mul_mem_mul (Ideal.subset_span ha) (Ideal.subset_span hb)
    · apply Ideal.mul_le.mpr
      intro a ha b hb
      induction ha using Submodule.span_induction with
      | mem a ha =>
        induction hb using Submodule.span_induction with
        | mem b hb =>
          apply Ideal.subset_span
          exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩
        | zero => simp
        | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
        | smul c x _ hx =>
          rw [smul_eq_mul, mul_left_comm]
          exact Ideal.mul_mem_left _ _ hx
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
      | smul c x _ hx =>
        rw [smul_eq_mul, mul_assoc]
        exact Ideal.mul_mem_left _ _ hx

theorem span_map (f : R →+* S) (l : List R) :
    Ideal.span {x | x ∈ l.map f} = Ideal.map f (Ideal.span {x | x ∈ l}) := by
  rw [Ideal.map_span]
  congr 1
  ext x
  simp only [Set.mem_setOf_eq, List.mem_map, Set.mem_image]

theorem span_map_generators (f : R →+* S) (l : List R) (n : ℕ) :
    Ideal.span {x | x ∈ (generators l n).map f} = (Ideal.span {x | x ∈ l.map f}) ^ n := by
  rw [span_map, span_generators, Ideal.map_pow, span_map]

end MultPower
