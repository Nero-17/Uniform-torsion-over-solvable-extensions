import Q473Plus.Lie.TraceSwapExtension

namespace Q473Plus.Effect.Swap

/-- In a split representation a diagonal matrix unit is a sum of one
outer product per copy. A nonzero unit excludes the empty sum. -/
theorem copies_ge_two_of_unit_expansion {N K : Type} [Field K]
    {m : ℕ} (x : Matrix N N K) (hx : x ≠ 0)
    (exclude : ∀ u v : N → K, (∀ i j, x i j = u i * v j) → False)
    (u v : Fin m → N → K)
    (expansion : ∀ i j, x i j = ∑ k, u k i * v k j) : 2 ≤ m := by
  cases m with
  | zero =>
    exfalso
    apply hx
    ext i j
    simpa using expansion i j
  | succ m =>
    cases m with
    | zero =>
      exfalso
      apply exclude (u 0) (v 0)
      intro i j
      simpa using expansion i j
    | succ m => omega

end Q473Plus.Effect.Swap
