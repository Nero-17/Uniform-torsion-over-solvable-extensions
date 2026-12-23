import Mathlib
namespace BombieriLangConjecture
namespace Arithmetic.VojtaInequality.SchemeSetting
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
variable (K) in
abbrev PluriForm (n m : ℕ) : Type := TensorPower K m (⋀[K]^n (Ω[K⁄k]))
def IndependentRatios (n m : ℕ) (ω : Fin (n + 1) → PluriForm k K n m) : Prop :=
  ω 0 ≠ 0 ∧ ∃ g : Fin n → K, AlgebraicIndependent k g ∧ ∀ i, ω i.succ = g i • ω 0

theorem geo_tuple_2832 {n m : ℕ}
    (e : PluriForm k K n m ≃ₗ[K] K)
    (d : PluriForm k K n m) (hd : d ≠ 0)
    (a : Fin n → PluriForm k K n m)
    (h : AlgebraicIndependent k (fun i => e (a i) / e d)) :
    ∃ ω : Fin (n + 1) → PluriForm k K n m,
      ω 0 = d ∧ (∀ i : Fin n, ω i.succ = a i) ∧
      IndependentRatios k n m ω ∧
      ∀ (e' : PluriForm k K n m ≃ₗ[K] K) (i : Fin n),
        e' (ω i.succ) / e' (ω 0) = e (a i) / e d := by
  have nz (u : PluriForm k K n m ≃ₗ[K] K) : u d ≠ 0 :=
    fun he => hd (u.injective (he.trans (map_zero u).symm))
  have mul (i : Fin n) : a i = (e (a i) / e d) • d := by
    apply e.injective
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ (nz e)]
  let ω : Fin (n + 1) → PluriForm k K n m := Fin.cons d a
  have hz : ω 0 = d := by simp [ω]
  have hs (i : Fin n) : ω i.succ = a i := by simp [ω]
  refine ⟨ω, hz, hs, ⟨by rwa [hz], _, h, ?_⟩, ?_⟩
  · intro i
    rw [hs, hz]
    exact mul i
  · intro e' i
    rw [hs, hz]
    apply (div_eq_iff (nz e')).mpr
    exact (congrArg e' (mul i)).trans (by rw [map_smul, smul_eq_mul])

end Arithmetic.VojtaInequality.SchemeSetting
end BombieriLangConjecture
