import Mathlib

namespace Q473.Aux2091
open Polynomial

variable (A : Type*) [CommRing A] [IsDomain A]
  {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K]

def Cleared (q : A) (p : K[X]) : Prop :=
  ∀ n : ℕ, ∃ a : A, algebraMap A K a = algebraMap A K q * p.coeff n

theorem clearFamily {ι : Type*} [Finite ι] (p : ι → K[X]) :
    ∃ q : A, q ≠ 0 ∧ ∀ i, Cleared A q (p i) := by
  classical
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors A)
    (fun j : Σ i : ι, ↥(p i).support => (p j.1).coeff j.2.val)
  refine ⟨q.val, nonZeroDivisors.ne_zero q.property, ?_⟩
  intro i n
  by_cases h : n ∈ (p i).support
  · obtain ⟨a, ha⟩ := hq ⟨i, n, h⟩
    exact ⟨a, ha.trans (Algebra.smul_def q.val ((p i).coeff n))⟩
  · have he : (p i).coeff n = 0 := by
      by_contra hn
      exact h (Polynomial.mem_support_iff.mpr hn)
    exact ⟨0, by simp [he]⟩

theorem clearMonicIdentities {ι κ : Type*} [Finite ι] [Finite κ]
    (f : K[X]) (hf : f.Monic) (entries : κ → K[X])
    (L R : ι → K[X]) (h : ∀ i, (L i - R i) %ₘ f = 0) :
    ∃ q : A, q ≠ 0 ∧ Cleared A q f ∧ (∀ j, Cleared A q (entries j)) ∧
      ∃ w : ι → K[X], ∀ i, L i - R i = f * w i ∧
        Cleared A q (L i) ∧ Cleared A q (R i) ∧ Cleared A q (w i) := by
  classical
  have hd : ∀ i, ∃ w : K[X], L i - R i = f * w :=
    fun i => (Polynomial.modByMonic_eq_zero_iff_dvd hf).mp (h i)
  choose w hw using hd
  let family : Option (κ ⊕ (ι ⊕ (ι ⊕ ι))) → K[X] :=
    fun t => t.elim f (Sum.elim entries (Sum.elim L (Sum.elim R w)))
  obtain ⟨q, hq, hc⟩ := clearFamily A family
  exact ⟨q, hq, hc none, fun j => hc (some (.inl j)), w, fun i =>
    ⟨hw i, hc (some (.inr (.inl i))), hc (some (.inr (.inr (.inl i)))),
      hc (some (.inr (.inr (.inr i))))⟩⟩

#print axioms clearMonicIdentities
end Q473.Aux2091
