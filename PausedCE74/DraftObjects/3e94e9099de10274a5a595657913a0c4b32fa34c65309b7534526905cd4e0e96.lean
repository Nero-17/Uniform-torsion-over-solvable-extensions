import Q473VolumeOrders
import Q473VolumePower
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
theorem rayChart_of_power_orders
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
    (markedOrder : ε * ((∑ i, v i : ℕ) : ℝ) < 1 →
      (if orderOf t = 0 then ε * ((∑ i, v i : ℕ) : ℝ) * e < 1 else e < orderOf t) →
      ∃ i, ∃ a : R, φ (equations i j) = z ^ e * a)
    (pull : ∀ (t : ↥(markedCoefficientSpace Z W hZ w m equations)) r,
      genericSection Z W w j (hZ j) r = t.val →
      ∃ b : R, f t = b * φ r * u ^ d * ∏ i, x i ^ l) :
    Vol473RayChart Z W hZ w m equations z f ∧
      ∃ powers : Finset ℕ, (∀ k ∈ powers, 0 < k ∧ t ^ k ≠ 1) ∧
        (ε * ((∑ i, v i : ℕ) : ℝ) < 1 →
          (if finite then (e : ℝ) < s else ε * e * ((∑ i, v i : ℕ) : ℝ) < 1) →
          ∀ (D : Type) (σ : Equiv.Perm D) (y : D), (σ ^ e) y = y →
            ∃ k ∈ powers, (σ ^ k) y = y) := by
  have convertMark :
      (if finite then (e : ℝ) < s else ε * e * ((∑ i, v i : ℕ) : ℝ) < 1) →
      (if orderOf t = 0 then ε * ((∑ i, v i : ℕ) : ℝ) * e < 1 else e < orderOf t) := by
    by_cases h : finite
    · rw [if_pos h, if_neg (hf.mp h), ho h]
      exact fun hlt => by exact_mod_cast hlt
    · have hz : orderOf t = 0 := by
        by_contra hn
        exact h (hf.mpr hn)
      rw [if_neg h, if_pos hz, mul_right_comm ε (e : ℝ)]
      exact id
  obtain ⟨powers, valid, cover⟩ := volume_short_ray_power_family t _ hw
  refine ⟨?_, powers, valid, fun _ h => cover e he (convertMark h)⟩
  exact rayChart_of_monomial_pullback Z W hZ w m equations z f j φ e l d ε s
    finite N x v u hε he hs coord clear corr
    (fun hs' h => markedOrder hs' (convertMark h)) pull

end Q473Plus.Cad
