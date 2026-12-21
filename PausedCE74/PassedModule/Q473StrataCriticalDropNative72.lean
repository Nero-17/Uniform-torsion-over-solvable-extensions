import Q473StrataShiftPairNative72
import Q473StrataProductSupportNative72
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem criticalDropNative72 {σ ι K β : Type*} [Field K] [LinearOrder β] [Fintype ι]
    (w : (σ →₀ ℕ) → β) (inj : Function.Injective w)
    (shift : ∀ a b t, w a < w b → w (t+a) < w (t+b))
    (g : ι → MvPolynomial σ K) (m : ι → σ →₀ ℕ)
    (lead : ∀ i, (g i).coeff (m i) ≠ 0)
    (tail : ∀ i t, (g i).coeff t ≠ 0 → t ≠ m i → w t < w (m i))
    (pairs : ∀ i j, ∃ q : ι → MvPolynomial σ K,
      pairNative33 (g i) (g j) (m i) (m j) = ∑ k, q k * g k ∧
      ∀ k n, ¬ w n < w (m i ⊔ m j) → (q k * g k).coeff n = 0)
    (x y : ι × (σ →₀ ℕ)) (he : w (x.2+m x.1) = w (y.2+m y.1)) :
    shiftedNative72 g x - shiftedNative72 g y ∈
      Submodule.span K (shiftedNative72 g '' {z | w (z.2+m z.1) < w (y.2+m y.1)}) := by
  classical
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  change w (a+m i) = w (b+m j) at he
  have eq := inj he
  have hs : m i ⊔ m j ≤ a + m i := sup_le le_add_self (by rw [eq]; exact le_add_self)
  let t := a + m i - (m i ⊔ m j)
  have ht : t + (m i ⊔ m j) = b+m j := (tsub_add_cancel_of_le hs).trans eq
  obtain ⟨q,hq,hb⟩ := pairs i j
  rw [shiftPairNative72 g m i j a b eq,hq,Finset.mul_sum]
  apply Submodule.sum_mem
  intro k _
  have bound := productSupportNative72 w shift inj (q k) (g k) (m k) (m i ⊔ m j)
    (lead k) (tail k) (hb k)
  have hex : q k * g k = ∑ u ∈ (q k).support, monomial u ((q k).coeff u) * g k := by
    rw [← Finset.sum_mul,expandNative72]
  rw [hex,Finset.mul_sum]
  apply Submodule.sum_mem
  intro u hu
  rw [← mul_assoc,monomial_mul,one_mul]
  have hl : w (t+u+m k) < w (b+m j) := by
    rw [add_assoc,← ht]
    exact shift _ _ t (bound u hu)
  have hm : monomial (t+u) (1 : K) * g k ∈
      Submodule.span K (shiftedNative72 g '' {z | w (z.2+m z.1) < w (b+m j)}) :=
    Submodule.subset_span ⟨(k,t+u),hl,rfl⟩
  simpa only [← smul_mul_assoc,smul_monomial,smul_eq_mul,mul_one] using
    Submodule.smul_mem _ ((q k).coeff u) hm

#print axioms criticalDropNative72
end Q473Plus.Effect.Payload.GeometricFamily.Ranked

