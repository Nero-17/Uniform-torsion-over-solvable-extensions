import Vol473RayJoin
import Vol473OrderJoin
open AlgebraicGeometry Filter Topology Module Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 450000

open scoped Classical
theorem rayChart_of_monomial_pullback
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
    (branch : ε * ((∑ i, v i : ℕ) : ℝ) < 1 →
      (if finite then (e : ℝ) < s else ε * e * ((∑ i, v i : ℕ) : ℝ) < 1) →
      ∃ i, ∃ a : R, φ (equations i j) = z ^ e * a)
    (pull : ∀ (t : ↥(markedCoefficientSpace Z W hZ w m equations)) r,
      genericSection Z W w j (hZ j) r = t.val →
      ∃ b : R, f t = b * φ r * u ^ d * ∏ i, x i ^ l) :
    Vol473RayChart Z W hZ w m equations z f := by
  refine Or.inr ⟨j, φ, e, l, d, ε, s, finite,
    (ε * ((∑ i, v i : ℕ) : ℝ) < 1 ∧
      (if finite then (e : ℝ) < s else ε * e * ((∑ i, v i : ℕ) : ℝ) < 1)),
    N, x, v, u, hε, ?_, hs, coord, clear, corr, ?_, ?_, ?_⟩
  · exact_mod_cast Nat.succ_le_of_lt he
  · intro h
    exact branch h.1 h.2
  · exact fun h k => ⟨h, k⟩
  · intro t r hr
    obtain ⟨b, hb⟩ := pull t r hr
    refine ⟨b, ?_⟩
    rw [hb, Finset.prod_pow]
    ring

end Q473Plus.Cad
