import SearchLift19Node

namespace Q473Plus.Effect.FiniteProof.Lift19

variable {I : Type} (J : I → Type) {D : ℕ} {r : I → ℕ}

def bSize : WidthKey I D → ℕ
  | .inl a => a.2.val + 1
  | .inr w => w.1

def pSize (_e : ∀ i, J i ≃ Fin (r i)) : WidthKey I D → ℕ
  | .inl a => r a.1 * (a.2.val + 1)
  | .inr w => w.2

def bEquiv (x : WidthKey I D) : baseIndex x ≃ Fin (bSize x) := by
  cases x <;> exact Equiv.refl _

def pEquiv (e : ∀ i, J i ≃ Fin (r i)) (x : WidthKey I D) :
    pointIndex J x ≃ Fin (pSize J e x) := by
  cases x with
  | inl a =>
    exact (Equiv.prodCongr (e a.1) (Equiv.refl (Fin (a.2.val + 1)))).trans finProdFinEquiv
  | inr w => exact Equiv.refl _

def fullEquiv (e : ∀ i, J i ≃ Fin (r i)) (x : WidthKey I D) :
    baseIndex x ⊕ pointIndex J x ≃ Fin (bSize x + pSize J e x) :=
  (Equiv.sumCongr (bEquiv x) (pEquiv J e x)).trans finSumFinEquiv

#print axioms fullEquiv
end Q473Plus.Effect.FiniteProof.Lift19
