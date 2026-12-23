import Mathlib

namespace Q473.Primary2353
open Submodule
open scoped Function

/-- T is the torsion group over the fixed field. Both uniform bounds
use the same finite table S, including when it is empty. -/
theorem primary_embedding {T : Type} [AddCommGroup T] (S : Finset ℕ) (e : ℕ → ℕ)
    (support : ∀ x : T, ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 ∧ n.primeFactors ⊆ S)
    (fixed : ∀ p ∈ S, ∀ x : T, ∀ k : ℕ, (p^k) • x = 0 → (p^e p) • x = 0) :
    Nonempty (T ↪ ((p : S) → torsionBy ℤ T ((p.val : ℤ)^e p.val))) := by
  classical
  let A := fun p : ℕ => torsionBy ℤ T ((p : ℤ)^e p)
  have decomp (x : T) : ∃ f : ∀ p, A p, ∑ p ∈ S, (f p : T) = x := by
    obtain ⟨n, hn, hx, hs⟩ := support x
    let q := fun p : ℕ => (p : ℤ)^n.factorization p
    have cop : (n.primeFactors : Set ℕ).Pairwise (IsCoprime on q) := by
      intro p hp r hr hpr
      apply Int.isCoprime_iff_nat_coprime.mpr
      simpa [q, Int.natAbs_pow] using
        ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hr)).mpr hpr).pow
            (n.factorization p) (n.factorization r)
    have prod : (∏ p ∈ n.primeFactors, q p) = (n : ℤ) := by
      unfold q
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
    have mem : x ∈ ⨆ p ∈ n.primeFactors, torsionBy ℤ T (q p) := by
      rw [iSup_torsionBy_eq_torsionBy_prod cop, prod, mem_torsionBy_iff]
      simpa using hx
    apply (mem_iSup_finset_iff_exists_sum (s := S) A x).mp
    suffices h : (⨆ p ∈ n.primeFactors, torsionBy ℤ T (q p)) ≤ ⨆ p ∈ S, A p from h mem
    refine iSup_le fun p => iSup_le fun hp => le_iSup₂_of_le p (hs hp) ?_
    intro y hy
    rw [mem_torsionBy_iff] at hy
    change y ∈ torsionBy ℤ T ((p : ℤ)^e p)
    rw [mem_torsionBy_iff]
    simpa only [← Nat.cast_pow, natCast_zsmul] using
      fixed p (hs hp) y (n.factorization p) (by
        simpa only [q, ← Nat.cast_pow, natCast_zsmul] using hy)
  choose f hf using decomp
  refine ⟨⟨fun x p => f x p.val, ?_⟩⟩
  intro x y h
  rw [← hf x, ← hf y]
  apply Finset.sum_congr rfl
  intro p hp
  exact congrArg Subtype.val (congrFun h ⟨p, hp⟩)

end Q473.Primary2353
