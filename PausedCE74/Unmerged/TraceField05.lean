import TraceMarked04

namespace Q473Plus.Lie.Primes
open Matrix Q473.Rank

/-- Descend the exclusion from a common overfield. Only matrices in the
marked family need descend to the common coefficient field. -/
theorem trace_field05 {N L K F : Type} [Fintype N] [DecidableEq N]
    [Field L] [Field K] [Field F] [CharZero K]
    (iC : K →+* ℂ) (iF : K →+* F) (f : ℂ →+* L) (j : F →+* L)
    (comm : ∀ a, j (iF a) = f (iC a)) {E : Subalgebra ℂ (Matrix N N ℂ)}
    {n : ℕ} {d : Fin n → ℕ} (g : ℕ)
    (e : ∀ i, Fin (d i) → Fin (d i) → Matrix N N ℂ) (m : Fin n → ℕ)
    (hm : ∀ i, 2 ≤ m i ∧ m i ≤ 2*g)
    (mul : ∀ i a b c k, e i a b * e i c k = if b = c then e i a k else 0)
    (orth : ∀ i j, i ≠ j → ∀ a b c k, e i a b * e j c k = 0)
    (total : ∑ i, ∑ a, e i a a = 1)
    (diag : ∀ i a, (e i a a).trace = (m i : ℂ))
    (mem : ∀ i a b, e i a b ∈ E)
    (sp : ∀ x ∈ E, ∃ c : (Σ i, Fin (d i) × Fin (d i)) → ℂ,
      x = ∑ t, c t • e t.1 t.2.1 t.2.2)
    (S : Set (Matrix N N K)) (desc : ∀ x ∈ S, iC.mapMatrix x ∈ E)
    (u v : N → F)
    (hx : vecMulVec u v ∈ Submodule.span F (iF.mapMatrix '' S)) :
    vecMulVec u v = 0 := by
  let W := Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N ℂ)))
  have transfer : ∀ x ∈ Submodule.span F (iF.mapMatrix '' S), j.mapMatrix x ∈ W := by
    intro x h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      apply Submodule.subset_span
      refine ⟨iC.mapMatrix y, desc y hy, ?_⟩
      ext a b
      exact (comm (y a b)).symm
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ h₁ h₂ => rw [map_add]; exact W.add_mem h₁ h₂
    | smul a x _ h₁ =>
      have eq : j.mapMatrix (a • x) = j a • j.mapMatrix x := by
        ext b c
        change j (a * x b c) = j a * j (x b c)
        exact map_mul j _ _
      rw [eq]
      exact W.smul_mem _ h₁
  have eq : j.mapMatrix (vecMulVec u v) = vecMulVec (j ∘ u) (j ∘ v) := by
    ext a b
    exact map_mul j (u a) (v b)
  have h := transfer _ hx
  rw [eq] at h
  have hz := trace_marked_outer_ce74 f g e m hm mul orth total diag mem sp
    (j ∘ u) (j ∘ v) h
  ext a b
  apply j.injective
  change j (u a * v b) = j 0
  rw [map_mul, map_zero]
  exact congrArg (fun M : Matrix N N L => M a b) hz

end Q473Plus.Lie.Primes
