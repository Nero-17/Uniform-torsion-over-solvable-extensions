import Q473Plus.Lie.Multiplicity

namespace Q473Plus.Lie.Nearby

/-- The centre already witnesses CM when its degree is twice the dimension.
The conclusion supplies the nonCM argument of no_cm_block_rank_end19. -/
theorem nonCM_of_centre_degree_end19 {B : Type}
    (t s centreDegree dimension : B → ℕ)
    (homology : ∀ i, 2 * dimension i = t i * (s i ^ 2 * centreDegree i))
    (noFullCentre : ∀ i, centreDegree i ≠ 2 * dimension i) :
    ∀ i, t i = 1 → s i = 1 → False := by
  intro i ht hs
  apply noFullCentre i
  simpa only [ht, hs, one_pow, one_mul] using (homology i).symm

end Q473Plus.Lie.Nearby
