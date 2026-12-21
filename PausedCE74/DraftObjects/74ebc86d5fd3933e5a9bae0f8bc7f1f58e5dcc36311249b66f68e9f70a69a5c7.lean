import Mathlib
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial
variable (R : Type*) [CommRing R] [IsDomain R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K]

private theorem clearFiniteCoefficientsNative32 {I : Type*} (c : I → K) (s : Finset I) :
    ∃ d : R, d ≠ 0 ∧ ∀ i ∈ s, ∃ a : R,
      algebraMap R K a = algebraMap R K d * c i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert n s _ ih =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨⟨a,b⟩,hb⟩ := IsLocalization.surj (nonZeroDivisors R) (c n)
    have bn : b.val ≠ 0 := nonZeroDivisors.ne_zero b.property
    have eq : c n * algebraMap R K b.val = algebraMap R K a := hb
    refine ⟨d * b.val, mul_ne_zero hd bn, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · refine ⟨d * a, ?_⟩
      rw [map_mul, map_mul, ← eq]
      ring
    · obtain ⟨c,hc⟩ := h i hi
      refine ⟨b.val * c, ?_⟩
      rw [map_mul, map_mul, hc]
      ring


theorem clearMonicFamilyNative32 {I σ : Type*} [Fintype I]
    (p : I → MvPolynomial σ K) (m : I → (σ →₀ ℕ))
    (monic : ∀ i, _root_.MvPolynomial.coeff (m i) (p i) = 1) :
    ∃ (d : R) (a : I → (σ →₀ ℕ) → R), d ≠ 0 ∧
      (∀ i n, algebraMap R K (a i n) = algebraMap R K d * _root_.MvPolynomial.coeff n (p i)) ∧
      (∀ i, a i (m i) = d) ∧ (∀ i n, n ∉ (p i).support → a i n = 0) := by
  classical
  let s := Finset.univ.biUnion fun i => (p i).support.image (Prod.mk i)
  obtain ⟨d,hd,h⟩ := clearFiniteCoefficientsNative32 R
    (fun z : I × (σ →₀ ℕ) => _root_.MvPolynomial.coeff z.2 (p z.1)) s
  have all : ∀ i n, ∃ a : R, algebraMap R K a = algebraMap R K d * _root_.MvPolynomial.coeff n (p i) := by
    intro i n
    by_cases hn : n ∈ (p i).support
    · exact h (i,n) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image.mpr ⟨n,hn,rfl⟩⟩)
    · have hz : _root_.MvPolynomial.coeff n (p i) = 0 := by
        by_contra ne
        exact hn (_root_.MvPolynomial.mem_support_iff.mpr ne)
      exact ⟨0,by rw [map_zero,hz,mul_zero]⟩
  choose a ha using all
  refine ⟨d,a,hd,ha,?_,?_⟩
  · intro i
    apply IsFractionRing.injective R K
    rw [ha,monic,mul_one]
  · intro i n hn
    have hz : _root_.MvPolynomial.coeff n (p i) = 0 := by
      by_contra ne
      exact hn (_root_.MvPolynomial.mem_support_iff.mpr ne)
    apply IsFractionRing.injective R K
    rw [ha,hz,mul_zero,map_zero]

theorem commonLeadingNative32 {I σ : Type*} [Fintype I]
    (p : I → MvPolynomial σ K) (m : I → (σ →₀ ℕ))
    (monic : ∀ i, _root_.MvPolynomial.coeff (m i) (p i) = 1)
    (below : (σ →₀ ℕ) → (σ →₀ ℕ) → Prop)
    (maximal : ∀ i n, n ∈ (p i).support → n ≠ m i → below n (m i)) :
    ∃ (d : R) (a : I → (σ →₀ ℕ) → R), d ≠ 0 ∧
      (∀ i n, algebraMap R K (a i n) = algebraMap R K d * _root_.MvPolynomial.coeff n (p i)) ∧
      ∀ {L : Type*} [Field L] (f : R →+* L), f d ≠ 0 → ∀ i,
        f (a i (m i)) ≠ 0 ∧ ∀ n, f (a i n) ≠ 0 → n ≠ m i → below n (m i) := by
  obtain ⟨d,a,hd,ha,lead,zero⟩ := clearMonicFamilyNative32 R p m monic
  refine ⟨d,a,hd,ha,?_⟩
  intro L inst f hf i
  refine ⟨by rw [lead]; exact hf,?_⟩
  intro n hn ne
  refine maximal i n ?_ ne
  by_contra h
  exact hn (by rw [zero i n h,map_zero])

#print axioms commonLeadingNative32
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

