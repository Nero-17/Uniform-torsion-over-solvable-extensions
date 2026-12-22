import SearchExtend19
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace Q473Plus.Effect.FiniteProof.Extend19

variable {α ι : Type} (F : α → Type) [∀ a, Field (F a)]
  (eqs neq : ∀ a, List (MvPolynomial ι (F a)))

def tagged (a : α) (n : ℕ) : Prop :=
  ∃ s : Finset (ι → F a), n = s.card ∧ ∀ x ∈ s, satisfies (eqs a) (neq a) x

theorem fixedExtension (a b : α) [Algebra (F a) (F b)]
    [FiniteDimensional (F a) (F b)]
    (he : eqs b = (eqs a).map (MvPolynomial.map (algebraMap (F a) (F b))))
    (hn : neq b = (neq a).map (MvPolynomial.map (algebraMap (F a) (F b))))
    (n : ℕ) (h : tagged F eqs neq a n) :
    sampleCheck (tagged F eqs neq) n (.extend b) := by
  obtain ⟨s,rfl,hs⟩ := h
  apply extendSample _ b (algebraMap (F a) (F b)) (eqs a) (neq a) s hs
  intro t ht
  exact ⟨t,rfl,by rw [he, hn]; exact ht⟩

#print axioms fixedExtension
end Q473Plus.Effect.FiniteProof.Extend19
