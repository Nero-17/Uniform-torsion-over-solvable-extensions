import Mathlib

namespace Q473.CE74

/-- Transport of a local expansion along a centre, with the naturality
laws for differentials, exterior products and tensor products explicit. -/
theorem s11_b2842_2_conditional
    {R K D E W X M N : Type*} [CommRing R] [Field K]
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module K N]
    (V : Subring K) (centre : R →+* V)
    (dR : R → D) (dK : K → E) (dMap : D → E)
    (n m : ℕ) (wR : (Fin n → D) → W) (wK : (Fin n → E) → X)
    (wMap : W → X) (tR : (Fin m → W) → M) (tK : (Fin m → X) → N)
    (transport : M →+ N)
    (hd : ∀ r, dMap (dR r) = dK (centre r : K))
    (hw : ∀ u, wMap (wR u) = wK (fun j => dMap (u j)))
    (ht : ∀ u, transport (tR u) = tK (fun i => wMap (u i)))
    (hs : ∀ (r : R) (y : M), transport (r • y) = (centre r : K) • transport y)
    {ι : Type*} (s : Finset ι) (a : ι → R) (b : ι → Fin m → Fin n → R)
    (x : M)
    (hx : x = ∑ k ∈ s, a k • tR (fun i => wR (fun j => dR (b k i j)))) :
    (transport x = ∑ k ∈ s, (centre (a k) : K) •
      tK (fun i => wK (fun j => dK (centre (b k i j) : K)))) ∧
    (∀ k, (centre (a k) : K) ∈ V) ∧
    (∀ k i j, (centre (b k i j) : K) ∈ V) := by
  refine ⟨?_, fun k => (centre (a k)).property,
    fun k i j => (centre (b k i j)).property⟩
  rw [hx, map_sum]
  exact Finset.sum_congr rfl (fun k _ => by simp only [hs, ht, hw, hd])

end Q473.CE74

