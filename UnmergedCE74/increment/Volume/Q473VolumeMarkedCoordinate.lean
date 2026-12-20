import Q473VolumePowerOrders
import Q473VolumePower
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
theorem rayChart_of_marked_coordinate
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {J ι : Type} (W : J → Z.Opens) [∀ j, Nonempty (W j)] [∀ j, Algebra ℂ Γ(Z, W j)]
    (hZ : ∀ j (c : ℂ), Z.germToFunctionField (W j) (algebraMap ℂ Γ(Z, W j) c) =
      algebraMap ℂ Z.functionField c)
    (w : J → Z.functionFieldˣ) (m : ℕ) (equations : ι → ∀ j, Γ(Z, W j))
    {R : Type*} [CommRing R]
    (z : R) (f : ↥(markedCoefficientSpace Z W hZ w m equations) → R)
    (j : J) (φ : Γ(Z, W j) →+* R) (e l d : ℕ) (ε s : ℝ)
    (finite : Prop) (N : ℕ) (x : Fin N → R) (v : Fin N → ℕ) (u : R)
    (hε : 0 < ε) (he : 0 < e) (hs : 0 < s)
    (coord : ∀ i, ∃ a : R, x i = z ^ (e * v i) * a)
    (clear : (l : ℝ) = m * ε)
    (corr : finite → ε * ((∑ i, v i : ℕ) : ℝ) < 1 →
      (d : ℝ) * s = m ∧ ∃ b : R, u = z ^ e * b)
    {A : Type} [Group A] (t : A)
    (hf : finite ↔ orderOf t ≠ 0) (ho : finite → s = (orderOf t : ℝ))
    (hw : 0 < ε * ((∑ i, v i : ℕ) : ℝ))
    (markedCoordinate : ε * ((∑ i, v i : ℕ) : ℝ) < 1 →
      (if orderOf t = 0 then ε * ((∑ i, v i : ℕ) : ℝ) * e < 1 else e < orderOf t) →
      ∃ i, ∃ q : Fin N, 0 < v q ∧ x q ∣ φ (equations i j))
    (pull : ∀ (t : ↥(markedCoefficientSpace Z W hZ w m equations)) r,
      genericSection Z W w j (hZ j) r = t.val →
      ∃ b : R, f t = b * φ r * u ^ d * ∏ i, x i ^ l) :
    Vol473RayChart Z W hZ w m equations z f ∧
      ∃ powers : Finset ℕ, (∀ k ∈ powers, 0 < k ∧ t ^ k ≠ 1) ∧
        (ε * ((∑ i, v i : ℕ) : ℝ) < 1 →
          (if finite then (e : ℝ) < s else ε * e * ((∑ i, v i : ℕ) : ℝ) < 1) →
          ∀ (D : Type) (σ : Equiv.Perm D) (y : D), (σ ^ e) y = y →
            ∃ k ∈ powers, (σ ^ k) y = y) := by
  refine rayChart_of_power_orders Z W hZ w m equations z f j φ e l d ε s finite
    N x v u hε he hs coord clear corr t hf ho hw ?_ pull
  intro short bad
  obtain ⟨i, q, hq, hdiv⟩ := markedCoordinate short bad
  have hle : e ≤ e * v q := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left e (show 1 ≤ v q from hq)
  have hx : z ^ (e * v q) ∣ x q := coord q
  exact ⟨i, dvd_trans (pow_dvd_pow z hle) (dvd_trans hx hdiv)⟩

end Q473Plus.Cad
