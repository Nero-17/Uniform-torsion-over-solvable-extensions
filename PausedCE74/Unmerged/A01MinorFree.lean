import MinorSame

namespace Q473Plus.Lie.Grid

/-- The common linear term cancels before denominators are cleared. -/
theorem minorFraction_bracket_free_linear {R K ι τ : Type} [CommRing R] [Field K]
    [Fintype τ] (φ : R →+* K) (p : R) (hp : φ p ≠ 0)
    (F : Finset ι) (C D : ι → τ → τ → R)
    (N s : ℕ) (hs : 2*s ≤ N)
    (a b : τ → R) (u v : τ → K) (w : ι → K)
    (ha : ∀ j, φ (a j) = φ p ^ s * u j)
    (hb : ∀ j, φ (b j) = φ p ^ s * v j)
    (near : ∀ i ∈ F, ∀ j k, p^N ∣ C i j k - D i j k) :
    ∀ i ∈ F, ∃ z : R,
      ((∑ j, ∑ k, φ (C i j k) * u j * v k) - w i) -
      ((∑ j, ∑ k, φ (D i j k) * u j * v k) - w i) =
        φ p ^ (N - 2*s) * φ z := by
  intro i hi
  obtain ⟨z, hz⟩ := minorFraction_bracket_same φ p hp F C D N s hs
    a b (fun _ => 0) u v (fun _ => 0) ha hb (fun _ => by simp) near i hi
  refine ⟨z, ?_⟩
  rw [sub_sub_sub_cancel_right]
  simpa only [sub_zero] using hz

end Q473Plus.Lie.Grid
