import GenDetect69

namespace Q473Plus.Lie.Grid.Model
open Matrix Filter Topology
open scoped commutatorElement
variable {p d : ℕ} [Fact p.Prime] {G : Type*} [Group G]

theorem integral_minor90 (M : Matrix (Fin d) (Fin d) ℤ)
    (nz : ((Int.castRingHom ℚ).mapMatrix M).det ≠ 0) :
    ((Int.castRingHom ℤ_[p]).mapMatrix M).det ≠ 0 := by
  have h : M.det ≠ 0 := by
    intro e
    apply nz
    rw [← RingHom.map_det, e, map_zero]
  rw [← RingHom.map_det]
  change (M.det : ℤ_[p]) ≠ 0
  exact_mod_cast h

theorem integral_detect90 (τ : G →* (Matrix (Fin d) (Fin d) ℤ_[p])ˣ)
    (D : ℕ → Subgroup G) (step : ∀ n, (⁅D n,D n⁆ : Subgroup G) ≤ D (n+1))
    {ι : Type*} [Fintype ι] (r : ι → Matrix (Fin d) (Fin d) ℤ_[p])
    (start : ∀ X ∈ Set.range r, ∃ (Z : ℕ → Matrix (Fin d) (Fin d) ℤ_[p]) (r : ℕ → ℕ)
      (u : ℕ → (Matrix (Fin d) (Fin d) ℤ_[p])ˣ), Tendsto r atTop atTop ∧
      (∀ m, u m ∈ (D 0).map τ) ∧
      ∀ m, (u m).val - 1 = (p : ℤ_[p]) ^ r m • (X + (p : ℤ_[p]) ^ m • Z m))
    (c : ℕ) (coeff : ι → ι → ι → ℤ_[p])
    (rep : ∀ i, (p : ℤ_[p]) ^ c • r i =
      ∑ j, ∑ k, coeff i j k • (r j * r k - r k * r j))
    (h : ℕ) (pick : Fin d → ι) (row : Fin d → Fin d)
    (Z : ι → Matrix (Fin d) (Fin d) ℤ)
    (same : ∀ i, r i = (Int.castRingHom ℤ_[p]).mapMatrix (Z i))
    (nz : ((Int.castRingHom ℚ).mapMatrix
      (Matrix.of fun i j => Z (pick i) (row i) j)).det ≠ 0)
    (x : Fin d → ℤ_[p]) (hx : x ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ H : Subgroup G, (D h).map τ ≤ H.map τ →
      ∀ k : ℕ, (∀ a : H, (τ a.val).val.map (PadicInt.toZModPow k) *ᵥ
        (fun j => PadicInt.toZModPow k (x j)) = (fun j => PadicInt.toZModPow k (x j))) →
        k < n := by
  refine gen_detect69 τ D step r start c coeff rep h pick row ?_ x hx
  have eq : (Matrix.of fun i j => r (pick i) (row i) j) =
      (Int.castRingHom ℤ_[p]).mapMatrix (Matrix.of fun i j => Z (pick i) (row i) j) := by
    ext i j
    simp only [Matrix.of_apply, same]
    rfl
  rw [eq]
  exact integral_minor90 _ nz

end Q473Plus.Lie.Grid.Model
