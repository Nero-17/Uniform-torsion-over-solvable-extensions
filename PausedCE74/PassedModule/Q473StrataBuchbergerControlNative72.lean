import Q473StrataCriticalDropNative72
import Q473StrataTopControlNative72
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem buchbergerControlNative72 {σ ι K β : Type*} [Field K] [LinearOrder β] [Fintype ι]
    (w : (σ →₀ ℕ) → β) (inj : Function.Injective w)
    (wf : WellFounded ((· < ·) : β → β → Prop))
    (shift : ∀ a b t, w a < w b → w (t+a) < w (t+b))
    (g : ι → MvPolynomial σ K) (m : ι → σ →₀ ℕ)
    (r : K) (hr : r ≠ 0) (lead : ∀ i, (g i).coeff (m i) = r)
    (tail : ∀ i t, (g i).coeff t ≠ 0 → t ≠ m i → w t < w (m i))
    (pairs : ∀ i j, ∃ q : ι → MvPolynomial σ K,
      pairNative33 (g i) (g j) (m i) (m j) = ∑ k, q k * g k ∧
      ∀ k n, ¬ w n < w (m i ⊔ m j) → (q k * g k).coeff n = 0)
    (p : MvPolynomial σ K) (hp : p ∈ Ideal.span (Set.range g)) (hne : p ≠ 0) :
    ∃ n, p.coeff n ≠ 0 ∧ ∃ i, m i ≤ n := by
  let b := fun a : ι × (σ →₀ ℕ) => w (a.2 + m a.1)
  let c : ι × (σ →₀ ℕ) → MvPolynomial σ K →ₗ[K] K := fun a =>
    { toFun := fun q => q.coeff (a.2 + m a.1)
      map_add' := by intro x y; simp
      map_smul' := by intro x y; simp }
  have hlow : ∀ i j, b i < b j → c j (shiftedNative72 g i) = 0 := by
    intro i j hij
    exact shiftZeroNative72 w shift (g i.1) i.2 (m i.1) (j.2+m j.1) (tail i.1) hij
  have htop : ∀ i j, b i = b j → c j (shiftedNative72 g i) = r := by
    intro i j hij
    change (monomial i.2 1 * g i.1).coeff (j.2 + m j.1) = r
    rw [← (show i.2 + m i.1 = j.2 + m j.1 from inj hij),shiftCoeffNative72,lead]
  obtain ⟨j,hj⟩ := topControlNative72 wf (shiftedNative72 g) b c r hr hlow htop
    (criticalDropNative72 w inj shift g m (fun i => by rw [lead]; exact hr) tail pairs)
    p (shiftedSpanNative72 g p hp) hne
  exact ⟨j.2 + m j.1,hj,j.1,le_add_self⟩

#print axioms buchbergerControlNative72
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
