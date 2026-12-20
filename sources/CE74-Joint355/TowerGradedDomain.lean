import TowerRingChart
import TowerHilbertShift
namespace Q473Plus.Cad
open Filter Module

theorem quotient_mul_left_injective {R : Type*} [CommRing R]
    (I : Ideal R) (hI : I.IsPrime) (x : R) (hx : x ∉ I) :
    Function.Injective (fun y : R ⧸ I => Ideal.Quotient.mk I x * y) := by
  letI : I.IsPrime := hI
  have h : Ideal.Quotient.mk I x ≠ 0 := by
    intro he
    exact hx (Ideal.Quotient.eq_zero_iff_mem.mp he)
  intro a b hab
  exact mul_left_cancel₀ h hab

theorem mul_mem_succ_iff_of_homogeneous
    {R : Type} [CommRing R] [Algebra ℂ R] (V : ℕ → Submodule ℂ R)
    (decomp : ∀ a : R, ∃ (s : Finset ℕ) (f : ℕ → R),
      (∀ i, f i ∈ V i) ∧ a = ∑ i ∈ s, f i)
    (proj : ℕ → R →+ R)
    (same : ∀ i a, a ∈ V i → proj i a = a)
    (other : ∀ i j a, i ≠ j → a ∈ V j → proj i a = 0)
    (x : R) (reg : Function.Injective (fun a : R => x * a))
    (shift : ∀ i a, a ∈ V i → x * a ∈ V (i + 1))
    (n : ℕ) (a : R) : x * a ∈ V (n + 1) ↔ a ∈ V n := by
  refine ⟨fun ha => ?_, shift n a⟩
  have he : x * proj n a = proj (n + 1) (x * a) := by
    obtain ⟨s, f, hf, hsum⟩ := decomp a
    rw [hsum, map_sum, Finset.mul_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    by_cases h : n = i
    · subst i
      rw [same n _ (hf n), same (n + 1) _ (shift n _ (hf n))]
    · rw [other n i _ h (hf i), mul_zero,
          other (n + 1) (i + 1) _ (by omega) (shift i _ (hf i))]
  have hfix : proj n a = a := reg (he.trans (same _ _ ha))
  rw [← hfix]
  obtain ⟨s, f, hf, hsum⟩ := decomp a
  rw [hsum, map_sum]
  refine (V n).sum_mem ?_
  intro i _
  by_cases h : n = i
  · subst i
    rw [same n _ (hf n)]
    exact hf n
  · rw [other n i _ h (hf i)]
    exact (V n).zero_mem

theorem tower_hilbert_consecutive {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop)
    (W : ℕ → Type*) [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    (p : Polynomial ℝ)
    (hilbert : ∀ᶠ j in atTop, (finrank ℂ (W j) : ℝ) = p.eval (j : ℝ)) :
    (∀ᶠ k in atTop, (finrank ℂ (W (m k)) : ℝ) = p.eval (m k : ℝ)) ∧
    (∀ᶠ k in atTop, (finrank ℂ (W (m k - 1)) : ℝ) = p.eval ((m k : ℝ) - 1)) := by
  refine ⟨hm.eventually hilbert, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hilbert
  filter_upwards [hm.eventually (eventually_ge_atTop (N + 1))] with k hk
  have h1 : 1 ≤ m k := by omega
  rw [hN (m k - 1) (by omega), Nat.cast_sub h1, Nat.cast_one]
end Q473Plus.Cad
