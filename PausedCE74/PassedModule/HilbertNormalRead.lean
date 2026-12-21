import HilbertNormalCoeff

namespace Q473Plus.Effect.Payload.HilbertBoundedCode

variable {L I : Type} [Field L] {arity : I → Type} {n r : ℕ}

inductive Slot (S : ∀ i, Set (arity i → Fin r → L)) where
  | scalar (c : L)
  | coeff (i : I) (d : ℕ) (normal : Fin d → (arity i → Fin r → L) → L)
      (pivot : (arity i → Fin r → L) → L) (j : Fin d)
      (indep : LinearIndependent L (fun k => fun x : S i => normal k x.val))

def Slot.reads {S : ∀ i, Set (arity i → Fin r → L)} : Slot S → L → Prop
  | .scalar c, t => t = c
  | .coeff i d normal pivot j _, t =>
      ∃ a : Fin d → L, (∀ x ∈ S i, pivot x = ∑ k, a k * normal k x) ∧ t = a j

theorem Slot.functional {S : ∀ i, Set (arity i → Fin r → L)}
    (s : Slot S) {a b : L} (ha : s.reads a) (hb : s.reads b) : a = b := by
  cases s with
  | scalar c => exact Eq.trans ha (Eq.symm hb)
  | coeff i d normal pivot j indep =>
    obtain ⟨u,hu,rfl⟩ := ha
    obtain ⟨v,hv,rfl⟩ := hb
    exact congrFun (coefficient_unique (S i) normal pivot indep u v hu hv) j

theorem normal_injective (R : (Fin n → L) → ∀ i, Set (arity i → Fin r → L))
    (valid : (Fin n → L) → Prop)
    (layout : ∀ S : ∀ i, Set (arity i → Fin r → L), Fin n → Slot S)
    (normal : ∀ x, valid x → ∀ j, (layout (R x) j).reads (x j)) :
    Set.InjOn R {x | valid x} := by
  intro x hx y hy h
  funext j
  have h₁ := normal x hx j
  rw [h] at h₁
  exact Slot.functional _ h₁ (normal y hy j)

#print axioms normal_injective
end Q473Plus.Effect.Payload.HilbertBoundedCode
