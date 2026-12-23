import Mathlib

namespace Q473.CE74.Pair1205A

variable {K A P : Type*} [Field K] [AddCommGroup A] [AddCommGroup P]

/-- Choose a frame in each fibre. The complete section space is represented
by its subspace of regular sections among all pointwise functions. -/
def ev (H : Submodule K (A → K)) (x : A) : H →ₗ[K] K where
  toFun s := s.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A translation bundle isomorphism in these frames, with regularity in
both directions. No linear automorphism of the section space is supplied. -/
def Preserves (H : Submodule K (A → K)) (t : A) (u : A → Kˣ) : Prop :=
  ∀ f : A → K, f ∈ H ↔ (fun x => (u x : K) * f (x + t)) ∈ H

def pull (H : Submodule K (A → K)) (t : A) (u : A → Kˣ)
    (h : Preserves H t u) : H ≃ₗ[K] H where
  toFun s := ⟨fun x => (u x : K) * s.val (x + t), (h s.val).mp s.property⟩
  invFun s := ⟨fun y => (↑((u (y - t))⁻¹) : K) * s.val (y - t), by
    apply (h _).mpr
    simpa only [add_sub_cancel_right, ← mul_assoc, Units.mul_inv, one_mul] using s.property⟩
  left_inv s := by
    apply Subtype.ext
    funext y
    change (↑((u (y - t))⁻¹) : K) * ((u (y - t) : K) * s.val (y - t + t)) = s.val y
    rw [sub_add_cancel, ← mul_assoc, Units.inv_mul, one_mul]
  right_inv s := by
    apply Subtype.ext
    funext x
    change (u x : K) * ((↑((u (x + t - t))⁻¹) : K) * s.val (x + t - t)) = s.val x
    rw [add_sub_cancel_right, ← mul_assoc, Units.mul_inv, one_mul]
  map_add' s z := by
    apply Subtype.ext
    funext x
    exact mul_add (u x : K) (s.val (x + t)) (z.val (x + t))
  map_smul' c s := by
    apply Subtype.ext
    funext x
    exact mul_left_comm (u x : K) c (s.val (x + t))

/-- The zero class of the translation difference bundle means precisely
that a bundle isomorphism exists. On the dual, equality up to a unit
identifies the image projective point with the translated point. -/
theorem translation_lift (H : Submodule K (A → K)) (N : ℕ) (pol diff : A →+ P)
    (induced : ∀ x, diff x = (2 * N) • pol x)
    (trivial : ∀ x, diff x = 0 → ∃ u, Preserves H x u)
    (t : A) (ht : N • t = 0) :
    ∃ T : H ≃ₗ[K] H, ∃ U : (H →ₗ[K] K) ≃ₗ[K] (H →ₗ[K] K),
      (∀ l s, U l s = l (T s)) ∧
      ∀ x, ∃ c : Kˣ, U (ev H x) = (c : K) • ev H (x + t) := by
  have hz : diff t = 0 := by
    rw [induced, mul_smul, ← map_nsmul, ht, map_zero, smul_zero]
  obtain ⟨u, hu⟩ := trivial t hz
  let T := pull H t u hu
  refine ⟨T, T.symm.arrowCongr (LinearEquiv.refl K K), fun _ _ => rfl, ?_⟩
  intro x
  refine ⟨u x, ?_⟩
  exact LinearMap.ext fun _ => rfl

end Q473.CE74.Pair1205A
