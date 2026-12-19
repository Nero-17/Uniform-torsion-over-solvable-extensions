import Q473.PolarBridge.StarAction

/-! Mutually inverse integral block matrices induce mutually inverse maps
of the rational endomorphism space preserving the fourth-power lattice. -/

namespace Q473.PolarBridge

open Q473.Polar

variable {A : Type*} [NormedRing A] [Algebra ℚ A]

private theorem pairAction_add_left (M N : Matrix (Fin 2) (Fin 2) A) (u : A × A) :
    pairAction (M + N) u = pairAction M u + pairAction N u := by
  apply Prod.ext <;> simp [pairAction, add_mul] <;> abel

private theorem pairAction_add_right (M : Matrix (Fin 2) (Fin 2) A) (u v : A × A) :
    pairAction M (u + v) = pairAction M u + pairAction M v := by
  apply Prod.ext <;> simp [pairAction, mul_add] <;> abel

private theorem pairAction_mul (M N : Matrix (Fin 2) (Fin 2) A) (u : A × A) :
    pairAction (M * N) u = pairAction M (pairAction N u) := by
  apply Prod.ext <;>
    simp [pairAction, Matrix.mul_apply, Fin.sum_univ_two, mul_add, add_mul, mul_assoc] <;>
    abel

private theorem pairAction_one (u : A × A) : pairAction 1 u = u := by
  simp [pairAction, Matrix.one_apply]

private theorem pairAction_zero (u : A × A) : pairAction 0 u = 0 := by
  apply Prod.ext <;> simp [pairAction]

variable (F G : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) A))

theorem fourAction_pairEquiv (u : (A × A) × (A × A)) :
    fourAction F (pairEquiv A u) =
      pairEquiv A (pairAction (F 0 0) u.1 + pairAction (F 0 1) u.2,
        pairAction (F 1 0) u.1 + pairAction (F 1 1) u.2) := rfl

theorem fourAction_one (x : Fin 4 → A) : fourAction 1 x = x := by
  obtain ⟨u, rfl⟩ := (pairEquiv A).surjective x
  simp [fourAction_pairEquiv, Matrix.one_apply, pairAction_one, pairAction_zero]

theorem fourAction_mul (x : Fin 4 → A) :
    fourAction (F * G) x = fourAction F (fourAction G x) := by
  obtain ⟨u, rfl⟩ := (pairEquiv A).surjective x
  rw [fourAction_pairEquiv, fourAction_pairEquiv, fourAction_pairEquiv]
  apply congrArg (pairEquiv A)
  apply Prod.ext <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, pairAction_add_left,
      pairAction_mul, pairAction_add_right] <;> abel

theorem fourAction_add (x y : Fin 4 → A) :
    fourAction F (x + y) = fourAction F x + fourAction F y := by
  obtain ⟨u, rfl⟩ := (pairEquiv A).surjective x
  obtain ⟨v, rfl⟩ := (pairEquiv A).surjective y
  rw [← map_add, fourAction_pairEquiv, fourAction_pairEquiv, fourAction_pairEquiv, ← map_add]
  apply congrArg (pairEquiv A)
  apply Prod.ext <;> simp [pairAction_add_right] <;> abel

noncomputable def fourActionHom : (Fin 4 → A) →+ (Fin 4 → A) where
  toFun := fourAction F
  map_add' := fourAction_add F
  map_zero' := by
    have h := fourAction_add F 0 0
    rw [zero_add] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)

variable (hFG : F * G = 1) (hGF : G * F = 1)

noncomputable def fourActionEquiv : (Fin 4 → A) ≃ₗ[ℚ] (Fin 4 → A) where
  toFun := fourAction F
  invFun := fourAction G
  left_inv x := by rw [← fourAction_mul, hGF, fourAction_one]
  right_inv x := by rw [← fourAction_mul, hFG, fourAction_one]
  map_add' := fourAction_add F
  map_smul' r x := map_rat_smul (fourActionHom F) r x

theorem fourActionEquiv_apply (x : Fin 4 → A) :
    fourActionEquiv F G hFG hGF x = fourAction F x := rfl

variable (L : AddSubgroup A) (hmul : ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L)

include hmul in
private theorem pairAction_mem (M : Matrix (Fin 2) (Fin 2) A) (hM : ∀ i j, M i j ∈ L)
    {u : A × A} (hu : u ∈ L.prod L) : pairAction M u ∈ L.prod L :=
  ⟨L.add_mem (hmul _ (hM 0 0) _ hu.1) (hmul _ (hM 0 1) _ hu.2),
   L.add_mem (hmul _ (hM 1 0) _ hu.1) (hmul _ (hM 1 1) _ hu.2)⟩

include hmul in
theorem fourAction_mem (hF : ∀ i j a b, F i j a b ∈ L) {x : Fin 4 → A}
    (hx : x ∈ fourthLattice L) : fourAction F x ∈ fourthLattice L := by
  obtain ⟨u, rfl⟩ := (pairEquiv A).surjective x
  rw [pairEquiv_mem_fourthLattice] at hx
  rw [fourAction_pairEquiv, pairEquiv_mem_fourthLattice]
  exact ⟨(L.prod L).add_mem (pairAction_mem L hmul _ (hF 0 0) hx.1)
      (pairAction_mem L hmul _ (hF 0 1) hx.2),
    (L.prod L).add_mem (pairAction_mem L hmul _ (hF 1 0) hx.1)
      (pairAction_mem L hmul _ (hF 1 1) hx.2)⟩

include hmul in
theorem fourActionEquiv_mem (hF : ∀ i j a b, F i j a b ∈ L)
    (hG : ∀ i j a b, G i j a b ∈ L) (x : Fin 4 → A) :
    fourActionEquiv F G hFG hGF x ∈ fourthLattice L ↔ x ∈ fourthLattice L := by
  rw [fourActionEquiv_apply]
  constructor
  · intro hx
    have h := fourAction_mem G L hmul hG hx
    rwa [← fourAction_mul, hGF, fourAction_one] at h
  · exact fourAction_mem F L hmul hF

end Q473.PolarBridge
