import Q473StrataBuchbergerControlNative72
import Q473StrataActualBasisDimNative70
import Q473StrataAllPairsNative35
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open MvPolynomial

theorem pairSpecializedDimNative72 {σ ι κ R β : Type*} [CommRing R] [IsDomain R]
    [LinearOrder β] [Fintype ι] [Fintype κ] [Fintype σ]
    (w : (σ →₀ ℕ) → β) (inj : Function.Injective w)
    (wf : WellFounded ((· < ·) : β → β → Prop))
    (shift : ∀ a b t, w a < w b → w (t+a) < w (t+b))
    (deg : ∀ a b, w a < w b → a.sum (fun _ n => n) ≤ b.sum (fun _ n => n))
    (p : κ → MvPolynomial σ R) (g : ι → MvPolynomial σ R)
    (lead : R) (hl : lead ≠ 0) (m : ι → σ →₀ ℕ)
    (hc : ∀ i, (g i).coeff (m i) = lead)
    (tail : ∀ i t, (g i).coeff t ≠ 0 → t ≠ m i → w t < w (m i))
    (forward : ∀ k, ∃ (d : R) (q : ι → MvPolynomial σ R),
      C d * p k = ∑ i, q i * g i ∧ d ≠ 0)
    (backward : ∀ i, ∃ (d : R) (q : κ → MvPolynomial σ R),
      C d * g i = ∑ k, q k * p k ∧ d ≠ 0)
    (pairs : ∀ i j, ∃ (d : R) (q : ι → MvPolynomial σ R), d ≠ 0 ∧
      C d * pairNative33 (g i) (g j) (m i) (m j) = ∑ t, q t * g t ∧
      ∀ t n, ¬ w n < w (m i ⊔ m j) → (q t * g t).coeff n = 0) :
    ∃ s : R, s ≠ 0 ∧ ∀ {S : Type*} [Field S] (f : R →+* S), f s ≠ 0 →
      ringKrullDim (MvPolynomial σ S ⧸ Ideal.span (Set.range (fun k => MvPolynomial.map f (p k)))) =
        ringKrullDim (MvPolynomial σ S ⧸ initialSpanNative38 S m) := by
  obtain ⟨s,hs,h⟩ := allPairsNative35 p g lead hl m
    (fun i j => {n | w n < w (m i ⊔ m j)}) forward backward pairs
  refine ⟨s,hs,?_⟩
  intro S inst f hf
  obtain ⟨hl',span,ps⟩ := h f hf
  have hsupp := leadingSupportNative35 f g lead m (fun a b => w a < w b) hl' hc tail
  refine specializedBasisDimNative70 f _ g m span ?_ (fun a b => w a < w b)
    (InvImage.wf w wf) shift deg lead hl' hc tail
  rw [span]
  exact buchbergerControlNative72 w inj wf shift _ m (f lead) hl'
    (fun i => (hsupp i).1) (fun i => (hsupp i).2.2) ps

#print axioms pairSpecializedDimNative72
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
