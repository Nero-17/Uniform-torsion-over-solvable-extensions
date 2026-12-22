import SearchLift21Read
namespace Q473Plus.Effect.FiniteProof.Lift19
open Extend19 Payload Leaf19

private def targetReindex21 {B C X Y : Type} {n r : ℕ}
    (e : B ⊕ X ≃ Fin r) (base : C ≃ B ⊕ Fin n) (point : Y ≃ X) :
    C ⊕ Y ≃ Fin n ⊕ Fin r where
  toFun := targetIndex e base point
  invFun := Sum.elim (fun i => Sum.inl (base.symm (.inr i)))
    (fun j => Sum.elim (fun b => Sum.inl (base.symm (.inl b)))
      (fun x => Sum.inr (point.symm x)) (e.symm j))
  left_inv := by
    rintro (c | y)
    · obtain ⟨b | i, rfl⟩ := base.symm.surjective c <;> simp [targetIndex]
    · simp [targetIndex]
  right_inv := by
    rintro (i | j)
    · simp [targetIndex]
    · obtain ⟨b | x, rfl⟩ := e.surjective j <;> simp [targetIndex]

def targetEquiv21 {I : Type} (J : I → Type) {D : ℕ} {r : I → ℕ}
    (e : ∀ i, J i ≃ Fin (r i)) (x : WidthKey I D) :
    Fin (bSize x + 1) ⊕ Fin (pSize J e x) ≃ Fin 1 ⊕ Fin (bSize x + pSize J e x) :=
  targetReindex21 (fullEquiv J e x) (extraBase x 1) (pEquiv J e x).symm

theorem targetEquiv21_apply {I : Type} (J : I → Type) {D : ℕ} {r : I → ℕ}
    (e : ∀ i, J i ≃ Fin (r i)) (x : WidthKey I D) :
    (targetEquiv21 J e x).toFun =
      targetIndex (fullEquiv J e x) (extraBase x 1) (pEquiv J e x).symm := rfl

#print axioms targetEquiv21
end Q473Plus.Effect.FiniteProof.Lift19
