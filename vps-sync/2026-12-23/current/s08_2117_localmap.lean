import Mathlib

namespace Q473Plus.S08

theorem localmap2117 {A K ι : Type*} [CommRing A] [Field K] [Fintype ι]
    (q : A) (f : A →+* K) (hq : f q ≠ 0) (O : Subring K)
    (hf : ∀ a, f a ∈ O) (z : ι → Localization.Away q) :
    ∃ (g : Localization.Away q →+* K) (N : ℕ) (b : ι → A),
      (∀ a, g (algebraMap A (Localization.Away q) a) = f a) ∧
      ∀ i, z i * algebraMap A (Localization.Away q) q ^ N =
        algebraMap A (Localization.Away q) (b i) ∧
        g (z i) * f q ^ N = f (b i) ∧ f (b i) ∈ O := by
  let g : Localization.Away q →+* K := IsLocalization.Away.lift q (isUnit_iff_ne_zero.mpr hq)
  have hg (a : A) : g (algebraMap A (Localization.Away q) a) = f a :=
    IsLocalization.Away.lift_eq q (isUnit_iff_ne_zero.mpr hq) a
  choose n a ha using fun i => IsLocalization.Away.surj q (z i)
  let N := Finset.univ.sup n
  let b := fun i => a i * q ^ (N - n i)
  refine ⟨g, N, b, hg, ?_⟩
  intro i
  have hn : n i ≤ N := Finset.le_sup (f := n) (Finset.mem_univ i)
  have he : z i * algebraMap A (Localization.Away q) q ^ N =
      algebraMap A (Localization.Away q) (b i) := by
    unfold b
    rw [map_mul, map_pow, ← ha i, mul_assoc, ← pow_add, Nat.add_sub_of_le hn]
  refine ⟨he, ?_, hf _⟩
  simpa only [map_mul, map_pow, hg] using congrArg g he

end Q473Plus.S08
