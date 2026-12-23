import Mathlib

namespace CE74.S10.R2417

variable {ι G H : Type*} [Group G] [Group H]

/-- Use the same ordering on both coordinate lists. No commutativity
is needed to transport a fixed ordered product along one path. -/
def rayWord (x : ι → G) (v : ι → ℤ) (L : List ι) : G :=
  (L.map (fun i => x i ^ v i)).prod

theorem rayWord_conj (x y : ι → G) (g : G)
    (h : ∀ i, y i = g * x i * g⁻¹) (v : ι → ℤ) (L : List ι) :
    rayWord y v L = MulAut.conj g (rayWord x v L) := by
  have hc : ∀ i, y i = MulAut.conj g (x i) := h
  induction L with
  | nil => simp [rayWord]
  | cons i L ih =>
    change y i ^ v i * rayWord y v L =
      MulAut.conj g (x i ^ v i * rayWord x v L)
    rw [hc i, ih, map_mul, map_zpow]

theorem represented_ray (ρ : G →* H) (x y : ι → G) (g : G)
    (h : ∀ i, y i = g * x i * g⁻¹) (v : ι → ℤ) (L : List ι) :
    ρ (rayWord y v L) = MulAut.conj (ρ g) (ρ (rayWord x v L)) := by
  rw [rayWord_conj x y g h]
  change ρ (g * rayWord x v L * g⁻¹) = ρ g * ρ (rayWord x v L) * (ρ g)⁻¹
  rw [map_mul, map_mul, map_inv]

theorem ray_exponents (ρ : G →* H) (x y : ι → G) (g : G)
    (h : ∀ i, y i = g * x i * g⁻¹) (v : ι → ℤ) (L : List ι) :
    {n : ℕ | ρ (rayWord y v L) ^ n = 1} =
      {n : ℕ | ρ (rayWord x v L) ^ n = 1} := by
  ext n
  change ρ (rayWord y v L) ^ n = 1 ↔ ρ (rayWord x v L) ^ n = 1
  rw [represented_ray ρ x y g h, ← map_pow]
  constructor
  · intro e
    apply (MulAut.conj (ρ g)).injective
    rw [map_one, e]
  · intro e
    rw [e, map_one]

theorem finite_ray_iff (ρ : G →* H) (x y : ι → G) (g : G)
    (h : ∀ i, y i = g * x i * g⁻¹) (v : ι → ℤ) (L : List ι) :
    (∃ n : ℕ, 0 < n ∧ ρ (rayWord y v L) ^ n = 1) ↔
      (∃ n : ℕ, 0 < n ∧ ρ (rayWord x v L) ^ n = 1) := by
  change (∃ n : ℕ, 0 < n ∧ n ∈ {m : ℕ | ρ (rayWord y v L) ^ m = 1}) ↔ _
  rw [ray_exponents ρ x y g h v L]
  rfl

end CE74.S10.R2417
