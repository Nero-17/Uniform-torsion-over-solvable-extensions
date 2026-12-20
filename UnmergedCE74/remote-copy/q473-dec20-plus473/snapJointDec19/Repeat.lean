import Mathlib

namespace Q473Plus.Effect.Swap

/-- A repeated coordinate rectangle over the splitting field survives
integral normalization and reduction. The second copy may depend on the entry. -/
theorem repeated_rectangle_reduction
    {R L k I : Type*} [CommRing R] [Field L] [Field k]
    (ι : R →+* L) (hinj : Function.Injective ι) (π : R →+* k)
    (d : L) (hd : d ≠ 0) (x : Matrix I I R) (a : Matrix I I L)
    (scale : ∀ i j, d * ι (x i j) = a i j)
    (copies : ∀ i j, a i j ≠ 0 → ∃ r s,
      a r s = a i j ∧ a i s = 0 ∧ a r j = 0)
    (w u : I → k) (outer : ∀ i j, π (x i j) = w i * u j) :
    ∀ i j, π (x i j) = 0 := by
  have zero : ∀ i j, a i j = 0 → x i j = 0 := by
    intro i j h
    apply hinj
    rw [map_zero]
    exact (mul_eq_zero.mp ((scale i j).trans h)).resolve_left hd
  intro i j
  by_contra h
  have hn : a i j ≠ 0 := fun e => h (by rw [zero i j e, map_zero])
  obtain ⟨r, s, he, hs, hr⟩ := copies i j hn
  have eq : x r s = x i j :=
    hinj (mul_left_cancel₀ hd ((scale r s).trans (he.trans (scale i j).symm)))
  have det : π (x i j) * π (x r s) = π (x i s) * π (x r j) := by
    simp only [outer]
    ring
  rw [eq, zero i s hs, zero r j hr, map_zero, zero_mul] at det
  exact mul_ne_zero h h det

/-- Coordinates of a product of matrix algebras with repeated standard
modules. No finiteness or residue characteristic restriction is needed. -/
theorem repeated_block_rectangles
    {L B : Type*} [Field L] {J M : B → Type*}
    [∀ b, Nontrivial (M b)]
    (a : Matrix (Σ b, J b × M b) (Σ b, J b × M b) L)
    (block : ∀ b, Matrix (J b) (J b) L)
    (split : ∀ i j : (Σ b, J b × M b), i.1 ≠ j.1 → a i j = 0)
    (diag : ∀ b (i j : J b) (m : M b),
      a ⟨b, i, m⟩ ⟨b, j, m⟩ = block b i j)
    (off : ∀ b (i j : J b) (m n : M b), m ≠ n →
      a ⟨b, i, m⟩ ⟨b, j, n⟩ = 0) :
    ∀ i j, a i j ≠ 0 → ∃ r s,
      a r s = a i j ∧ a i s = 0 ∧ a r j = 0 := by
  rintro ⟨b, i, m⟩ ⟨c, j, n⟩ hn
  have e : b = c := by
    by_contra h
    exact hn (split _ _ h)
  subst c
  have f : m = n := by
    by_contra h
    exact hn (off b i j m n h)
  subst n
  obtain ⟨p, hp⟩ := exists_ne m
  exact ⟨⟨b, i, p⟩, ⟨b, j, p⟩, (diag b i j p).trans (diag b i j m).symm,
    off b i j m p hp.symm, off b i j p m hp⟩

end Q473Plus.Effect.Swap

