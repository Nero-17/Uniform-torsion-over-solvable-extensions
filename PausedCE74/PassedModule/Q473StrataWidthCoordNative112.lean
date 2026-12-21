import Mathlib
namespace Q473Plus.Effect.FiniteProof
theorem widthCoordNative112 {B C X Y : Type} {m n r s : ℕ}
    (eB : B ≃ Fin m) (eC : C ≃ Fin n) (eX : X ≃ Fin r) (eY : Y ≃ Fin s)
    (hb : n = m + 1) (hr : s = r) :
    Nonempty (C ≃ B ⊕ Fin 1) ∧ Nonempty (Y ≃ X) := by
  subst n
  subst s
  exact ⟨⟨(eC.trans finSumFinEquiv.symm).trans
    (Equiv.sumCongr eB.symm (Equiv.refl (Fin 1)))⟩, ⟨eY.trans eX.symm⟩⟩
end Q473Plus.Effect.FiniteProof
