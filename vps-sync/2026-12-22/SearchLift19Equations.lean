import SearchLift19Sample
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.MvPolynomial.Basic

namespace Q473Plus.Effect.FiniteProof.Lift19
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {n : ℕ}

def chartGraph (charts : List (List (MvPolynomial (Fin n) K) ×
    List (MvPolynomial (Fin n) K))) (y : Fin n → Ω) : Prop :=
  ∃ c ∈ charts, (∀ p ∈ c.1, MvPolynomial.aeval y p = 0) ∧
    (∀ p ∈ c.2, MvPolynomial.aeval y p ≠ 0)

theorem chart_stable (charts : List (List (MvPolynomial (Fin n) K) ×
    List (MvPolynomial (Fin n) K))) (y : Fin n → Ω) (τ : Ω ≃ₐ[K] Ω)
    (hy : chartGraph charts y) : chartGraph charts (τ ∘ y) := by
  have h : τ.toAlgHom.comp (MvPolynomial.aeval y) =
      MvPolynomial.aeval (τ ∘ y) := by
    ext i
    simp
  have he (p : MvPolynomial (Fin n) K) :
      MvPolynomial.aeval (τ ∘ y) p = τ (MvPolynomial.aeval y p) :=
    DFunLike.congr_fun h.symm p
  obtain ⟨c,hc,eq,ne⟩ := hy
  refine ⟨c,hc,?_,?_⟩
  · intro p hp
    rw [he,eq p hp,map_zero]
  · intro p hp
    rw [he]
    exact fun hn => ne p hp (τ.injective (hn.trans (map_zero τ).symm))

theorem chart_sample [CharZero K] [IsAlgClosure K Ω]
    {α : Type} (occ : α → ℕ → Prop) (b : α) (s : Finset ℕ) (D : ℕ)
    (L : (Fin n → Ω) → Prop)
    (charts : ℕ → List (List (MvPolynomial (Fin n) K) × List (MvPolynomial (Fin n) K)))
    (child : ℕ → ℕ → Prop) (e : ℕ ≃ (Fin n → K))
    (degree : ¬ ∃ f : Fin (D+1) → (Fin n → Ω), Function.Injective f ∧ ∀ i, L (f i))
    (total : ¬ ∃ x ∈ s, ¬ ∃ y : Fin n → Ω, chartGraph (charts x) y)
    (single : ¬ ∃ x ∈ s, ∃ y z : Fin n → Ω,
      chartGraph (charts x) y ∧ chartGraph (charts x) z ∧ y ≠ z)
    (valid : ∀ x ∈ s, ∀ y, chartGraph (charts x) y → L y)
    (inside : ∀ x ∈ s, ∀ z, chartGraph (charts x) (algebraMap K Ω ∘ e z) → child z x)
    (realize : ∀ z, L (algebraMap K Ω ∘ e z) → ∀ t : Finset ℕ, t ⊆ s →
      (∀ x ∈ t, child z x) → occ b t.card) :
    sampleCheck occ s.card (.branches D b) := by
  refine graph_sample occ b s D L (fun x => chartGraph (charts x)) child
    (fun z => algebraMap K Ω ∘ e z) ?_ (fun τ : Ω ≃ₐ[K] Ω => fun y => τ ∘ y)
    ?_ (fun x _ => chart_stable (charts x)) degree total single valid inside realize
  · intro a b hab
    exact e.injective (funext fun i => (algebraMap K Ω).injective (congrFun hab i))
  · intro y hy
    have hh (i : Fin n) : y i ∈ Set.range (algebraMap K Ω) := by
      rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
      intro τ
      exact congrFun (hy τ) i
    have hx (i : Fin n) : ∃ a : K, algebraMap K Ω a = y i := hh i
    choose z hz using hx
    refine ⟨e.symm z,?_⟩
    change algebraMap K Ω ∘ e (e.symm z) = y
    rw [e.apply_symm_apply]
    exact funext hz

#print axioms chart_sample
end Q473Plus.Effect.FiniteProof.Lift19
