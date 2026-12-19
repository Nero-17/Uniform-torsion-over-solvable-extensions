import Q473Plus.Lie.PullFrame
import Q473Plus.Lie.SpectralIntegers
import Q473Plus.Lie.LocalIntegersMap
namespace Q473Plus.Lie.Grid.Model
open Matrix Primes Nearby Q473Plus.Effect.Swap
noncomputable section
variable {p a g d : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra ℚ_[p] F]
  [Algebra.IsAlgebraic ℚ_[p] F] {J : Type} [Fintype J] [DecidableEq J] {s : J → ℕ}

def spectralBase (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra ℚ_[p] F]
    [Algebra.IsAlgebraic ℚ_[p] F] : ℤ_[p] →+* spectralIntegers p F :=
  ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])).codRestrict _ (by
    intro z
    rw [spectral_mem,RingHom.comp_apply,spectralNorm_extends]
    exact z.property)

set_option maxHeartbeats 1200000 in
theorem spectral_frame [CharZero F] (S : Set (Mat d p))
    (z : ∀ i, Fin (s i))
    (G : Matrix (Σ i, Fin (s i) × Fin (s i)) (Σ i, Fin (s i) × Fin (s i)) (spectralIntegers p F))
    (hd : G.det ∣ (p : (spectralIntegers p F))^a)
    (x : (Σ i, Fin (s i) × Fin (s i)) → Matrix (Fin d) (Fin d) F)
    (one : ∃ c : (Σ i, Fin (s i) × Fin (s i)) → (spectralIntegers p F), (1 : Matrix (Fin d) (Fin d) F) = ∑ t, c t • x t)
    (mul : ∀ i j, ∃ c : (Σ i, Fin (s i) × Fin (s i)) → (spectralIntegers p F), x i * x j = ∑ t, c t • x t)
    (hint : ∀ i k j, IsLocalization.IsInteger (spectralIntegers p F) (x i k j))
    (hg : ∀ i j, algebraMap (spectralIntegers p F) F (G i j) = Matrix.trace (x i * x j))
    (E : Subalgebra F (Matrix (Fin d) (Fin d) F)) (f : E ≃ₐ[F] Components s F)
    (he : ∀ t, x t ∈ E)
    (hspan : ∀ a ∈ E, ∃ c : (Σ i, Fin (s i) × Fin (s i)) → F, a = ∑ t, c t • x t)
    (R : Matrix (Fin d × Fin d) (Fin d × Fin d) F)
    (hR : ∀ i j a b, R (i,j) (a,b) = ∑ t, x t i a *
      (∑ k, (((algebraMap (spectralIntegers p F) F).mapMatrix G)⁻¹ t k) • x k) j b)
    (poly : swapPoly R (2*g) = 0)
    (mem : ∀ t : S, t.val.map ((algebraMap ℚ_[p] F).comp (algebraMap ℤ_[p] ℚ_[p])) ∈ E)
    (L : IntermediateField ℚ_[p] F) (O : LocalIntegers p L) :
    Nonempty (SplitFrame O S a) := by
  letI : Algebra ℤ_[p] (spectralIntegers p F) := (spectralBase p F).toAlgebra
  obtain ⟨φ,_,_,compat⟩ := O.map_to_closed (spectralIntegers p F) (fun _ => rfl)
  refine split_order_frame O S φ (spectral_prime_ne p F) (spectral_prime_nonunit p F)
    z G hd x one mul hint hg E f he hspan R hR poly ?_
  intro t
  convert mem t using 1
  ext i j
  simp only [Matrix.map_apply,RingHom.comp_apply,compat]
  rfl
end
end Q473Plus.Lie.Grid.Model
