import TraceField05

namespace Q473Plus.Lie.Primes
open Matrix

/-- The same integral endomorphism matrices are used in both scalar
extensions. No comparison map from the complex numbers to F is needed. -/
theorem integral_span_transfer06 {N F L : Type} [Fintype N] [DecidableEq N]
    [Field F] [Field L] (j : F →+* L) (f : ℂ →+* L)
    (S : Set (Matrix N N ℤ)) (E : Subalgebra ℂ (Matrix N N ℂ))
    (geom : ∀ A ∈ S, (Int.castRingHom ℂ).mapMatrix A ∈ E)
    (x : Matrix N N F)
    (hx : x ∈ Submodule.span F ((Int.castRingHom F).mapMatrix '' S)) :
    j.mapMatrix x ∈ Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N ℂ))) := by
  let W := Submodule.span L (f.mapMatrix '' (E : Set (Matrix N N ℂ)))
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨A,hA,rfl⟩ := h
    apply Submodule.subset_span
    refine ⟨_, geom A hA, ?_⟩
    ext a b
    change f ((A a b : ℤ) : ℂ) = j ((A a b : ℤ) : F)
    rw [map_intCast, map_intCast]
  | zero => rw [map_zero]; exact W.zero_mem
  | add x y _ _ h k => rw [map_add]; exact W.add_mem h k
  | smul a x _ h =>
    have e : j.mapMatrix (a • x) = j a • j.mapMatrix x := by
      ext b c
      exact map_mul j a (x b c)
    rw [e]
    exact W.smul_mem _ h

end Q473Plus.Lie.Primes
