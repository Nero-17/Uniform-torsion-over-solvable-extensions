import BlockMinor68

namespace Q473Plus.Lie.Nearby

variable {R : Type} [CommRing R]

theorem columnMinorDepth69 {I J : Type} (Z : Matrix I J R) (p : R) (n : ℕ)
    (w : I → R) (c : J → R) (hc : ∀ i j, p ^ n ∣ Z i j - w i * c j)
    (a b : I) (u v : J) :
    p ^ n ∣ Z a u * Z b v - Z a v * Z b u := by
  obtain ⟨x,hx⟩ := hc a u
  obtain ⟨y,hy⟩ := hc b v
  obtain ⟨s,hs⟩ := hc a v
  obtain ⟨t,ht⟩ := hc b u
  refine ⟨x * Z b v + w a * c u * y - s * Z b u - w a * c v * t, ?_⟩
  linear_combination Z b v * hx + w a * c u * hy - Z b u * hs - w a * c v * ht

variable [IsDomain R]

theorem squareDepth69 (total : ∀ a b : R, a ∣ b ∨ b ∣ a)
    (p x : R) (n : ℕ) (hs : p ^ n ∣ x ^ 2) : p ^ (n / 2) ∣ x := by
  have h : p ^ (n / 2) * p ^ (n / 2) ∣ x * x := by
    rw [← pow_add, ← pow_two]
    exact dvd_trans (pow_dvd_pow p (by omega : n / 2 + n / 2 ≤ n)) hs
  rcases total (p ^ (n / 2)) x with hpx | hxp
  · exact hpx
  by_cases hx : x = 0
  · rw [hx]; exact dvd_zero _
  apply (mul_dvd_mul_iff_left hx).mp
  exact dvd_trans (mul_dvd_mul hxp (dvd_refl _)) h

theorem blockMinorDepth69 {B : Type} {d : ℕ} {m D : B → ℕ}
    (e : (Σ l, Fin (m l) × Fin (D l)) ≃ Fin d) (Z : Matrix (Fin d) (Fin d) R)
    (l : B) (k : Fin (m l))
    (off : ∀ q, l ≠ q → ∀ h u v, Z (e ⟨l,k,u⟩) (e ⟨q,h,v⟩) = 0)
    (cross : ∀ h : Fin (m l), k ≠ h → ∀ u v, Z (e ⟨l,k,u⟩) (e ⟨l,h,v⟩) = 0)
    (same : ∀ h : Fin (m l), ∀ u v,
      Z (e ⟨l,k,u⟩) (e ⟨l,k,v⟩) = Z (e ⟨l,h,u⟩) (e ⟨l,h,v⟩))
    (copies : 2 ≤ m l)
    (nz : Z.submatrix (fun u : Fin (D l) => e ⟨l,k,u⟩) id ≠ 0)
    (total : ∀ a b : R, a ∣ b ∨ b ∣ a) (p : R) (n : ℕ)
    (w c : Fin d → R) (hc : ∀ i j, p ^ n ∣ Z i j - w i * c j) :
    ∃ u v : Fin (D l), Z (e ⟨l,k,u⟩) (e ⟨l,k,v⟩) ≠ 0 ∧
      p ^ n ∣ Z (e ⟨l,k,u⟩) (e ⟨l,k,v⟩) ^ 2 ∧
      p ^ (n / 2) ∣ Z (e ⟨l,k,u⟩) (e ⟨l,k,v⟩) := by
  obtain ⟨h,u,v,kh,_,_,hne⟩ := rowBlockMinor68 e Z l k off cross same copies nz
  have hd := columnMinorDepth69 Z p n w c hc (e ⟨l,k,u⟩) (e ⟨l,h,u⟩)
    (e ⟨l,k,v⟩) (e ⟨l,h,v⟩)
  rw [← same h u v, cross h kh u v, zero_mul, sub_zero, ← pow_two] at hd hne
  exact ⟨u,v,fun hz => hne (by rw [hz]; simp),hd,squareDepth69 total p _ n hd⟩

theorem noRankOneMinor69 {I : Type} (Z : Matrix I I R) (a b u v : I)
    (nz : Z a u * Z b v - Z a v * Z b u ≠ 0)
    (w c : I → R) (eq : ∀ i j, Z i j = w i * c j) : False := by
  have hd := columnMinorDepth69 Z 0 1 w c (by intro i j; rw [eq, sub_self]; exact dvd_zero _) a b u v
  rw [pow_one, zero_dvd_iff] at hd
  exact nz hd

end Q473Plus.Lie.Nearby

