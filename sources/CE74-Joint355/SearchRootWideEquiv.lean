import SearchRootWideInstances
namespace Q473Plus.Effect.FiniteProof
variable {I : Type} (J : I → Type) {D : ℕ}

def baseWidth : WidthKey I D → ℕ
  | .inl x => x.2.val + 1
  | .inr w => w.1

def pointWidth (r : I → ℕ) : WidthKey I D → ℕ
  | .inl x => r x.1 * (x.2.val + 1)
  | .inr w => w.2

def baseEquiv (x : WidthKey I D) : baseIndex x ≃ Fin (baseWidth x) := by
  cases x <;> exact Equiv.refl _

def pointEquiv {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i)) (x : WidthKey I D) :
    pointIndex J x ≃ Fin (pointWidth r x) := by
  cases x with
  | inl a =>
    exact (Equiv.prodCongr (e a.1) (Equiv.refl (Fin (a.2.val + 1)))).trans finProdFinEquiv
  | inr w => exact Equiv.refl _

#print axioms baseEquiv
#print axioms pointEquiv
end Q473Plus.Effect.FiniteProof
