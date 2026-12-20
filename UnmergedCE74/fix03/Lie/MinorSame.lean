import MinorFraction
import MinorIdentity

namespace Q473Plus.Lie.Grid

/-- One integral lift of the two witnesses and the linear term serves
both evaluations of each bracket row. Only structure constants move. -/
theorem minorFraction_bracket_same {R K ι τ : Type} [CommRing R] [Field K]
    [Fintype τ] (φ : R →+* K) (p : R) (hp : φ p ≠ 0)
    (F : Finset ι) (C D : ι → τ → τ → R)
    (N s : ℕ) (hs : 2*s ≤ N)
    (a b : τ → R) (d : ι → R) (u v : τ → K) (w : ι → K)
    (ha : ∀ j, φ (a j) = φ p ^ s * u j)
    (hb : ∀ j, φ (b j) = φ p ^ s * v j)
    (hd : ∀ i, φ (d i) = φ p ^ s * w i)
    (near : ∀ i ∈ F, ∀ j k, p^N ∣ C i j k - D i j k) :
    ∀ i ∈ F, ∃ z : R,
      ((∑ j, ∑ k, φ (C i j k) * u j * v k) - w i) -
      ((∑ j, ∑ k, φ (D i j k) * u j * v k) - w i) =
        φ p ^ (N - 2*s) * φ z := by
  let num := fun (T : ι → τ → τ → R) (i : ι) =>
    (∑ j, ∑ k, T i j k * a j * b k) - p^s * d i
  have clear (T : ι → τ → τ → R) (i : ι) :
      φ (num T i) = φ p ^ (2*s) * ((∑ j, ∑ k, φ (T i j k) * u j * v k) - w i) := by
    simp only [num, map_sub, map_sum, map_mul, map_pow, ha, hb, hd]
    exact minorIdentity_bracket (φ p) s (fun j k => φ (T i j k)) u v (w i)
  refine minorFraction_precision φ p hp F (num C) (num D)
    (fun i => (∑ j, ∑ k, φ (C i j k) * u j * v k) - w i)
    (fun i => (∑ j, ∑ k, φ (D i j k) * u j * v k) - w i)
    N s hs ?_ (fun i _ => clear C i) (fun i _ => clear D i)
  intro i hi
  simp only [num, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j _
  apply Finset.dvd_sum
  intro k _
  rw [← sub_mul, ← sub_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (near i hi j k) _) _

end Q473Plus.Lie.Grid
