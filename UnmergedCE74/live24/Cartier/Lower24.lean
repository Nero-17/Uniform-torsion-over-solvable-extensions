import Finite09
namespace Cartier473
open scoped Pointwise

theorem lower_columns24 {R A : Type*} [CommRing R] [CommRing A] [DecidableEq A]
    (φ : R →+* A) (z H : R) (m n : ℕ) (hz : φ z = 1)
    (J K : Ideal A) (g : Finset A) (hg : Ideal.span (↑g : Set A) = K)
    {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (c p : ι → R) (b q : κ → R)
    (hp : ∀ a ∈ s, φ (p a) ∈ g ^ n)
    (hq : ∀ a ∈ t, φ (q a) ∈ J)
    (cert : z ^ m * H = (∑ a ∈ s, c a * p a) + (∑ a ∈ t, b a * q a)) :
    φ H ∈ K ^ n ⊔ J := by
  have e := congrArg φ cert
  simp only [map_mul, map_pow, hz, one_pow, one_mul, map_add, map_sum] at e
  rw [e, ← hg, ← products_span09]
  apply Submodule.mem_sup.mpr
  refine ⟨_, ?_, _, ?_, rfl⟩
  · exact Submodule.sum_mem _ (fun a ha =>
      Ideal.mul_mem_left _ _ (Ideal.subset_span (hp a ha)))
  · exact Submodule.sum_mem _ (fun a ha =>
      Ideal.mul_mem_left _ _ (hq a ha))
end Cartier473
