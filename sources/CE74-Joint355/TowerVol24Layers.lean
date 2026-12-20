import TowerVol24DVRMaps

open Module
namespace Q473Plus.Cad

/-- The base residue field acts on the truncated quotients. Its scalars
need only lift simultaneously at two adjacent levels and the residue field. -/
def tower_dvr_layers_of_lifts {K R : Type} [Field K] [CommRing R] [IsDomain R]
    (π : R) (hπ : π ≠ 0) (e f : ℕ)
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (degree : finrank K L = f)
    (T : ℕ → Type) [∀ j, CommRing (T j)] [∀ j, Module K (T j)]
    [∀ j, FiniteDimensional K (T j)]
    (q : ∀ j, R →+* T j) (s : R →+* L)
    (sq : ∀ j ≤ e, Function.Surjective (q j)) (ss : Function.Surjective s)
    (kq : ∀ j ≤ e, ∀ x, q j x = 0 ↔ π ^ j ∣ x)
    (ks : ∀ x, s x = 0 ↔ π ∣ x)
    (scalars : ∀ j < e, ∀ t : K, ∃ b : R,
      (∀ x, q j (b * x) = t • q j x) ∧
      (∀ x, q (j+1) (b * x) = t • q (j+1) x) ∧
      (∀ x, s (b * x) = t • s x)) :
    TowerDVRLayers K e f where
  residue := L
  degree := degree
  truncation := T
  zero := by
    have hz (x : T 0) : x = 0 := by
      obtain ⟨u, rfl⟩ := sq 0 (Nat.zero_le e) x
      exact (kq 0 (Nat.zero_le e) u).2 (by rw [pow_zero]; exact one_dvd u)
    letI : Subsingleton (T 0) := ⟨fun x y => (hz x).trans (hz y).symm⟩
    exact finrank_zero_of_subsingleton
  layers := by
    intro j hj
    exact tower_dvr_principal_exact (K := K) π hπ j (q j) (q (j+1)) s
      (sq j hj.le) (sq (j+1) hj) ss (kq j hj.le) (kq (j+1) hj) ks (scalars j hj)

#print axioms tower_dvr_layers_of_lifts
end Q473Plus.Cad
