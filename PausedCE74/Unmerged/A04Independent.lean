import Q473TateFrameAction

namespace Q473Plus.Cad.LevelThree.A04Independent

variable {Λ T : Type*} [AddCommGroup Λ] [AddCommGroup T]

def tripleRelation (Λ : Type*) [AddCommGroup Λ] : Setoid Λ where
  r x y := ∃ z : Λ, x - y = (3 : ℕ) • z
  iseqv := by
    constructor
    · intro x
      exact ⟨0, by simp⟩
    · rintro x y ⟨z, hz⟩
      exact ⟨-z, by rw [smul_neg, ← hz, neg_sub]⟩
    · rintro x y w ⟨z, hz⟩ ⟨v, hv⟩
      exact ⟨z + v, by rw [smul_add, ← hz, ← hv, sub_add_sub_cancel]⟩

variable (r : Λ →+ T) (ker : ∀ x, r x = 0 ↔ ∃ y : Λ, x = (3 : ℕ) • y)

include ker in
theorem tripleEq (x y : Λ) :
    r x = r y ↔ (tripleRelation Λ).r x y := by
  change r x = r y ↔ ∃ z : Λ, x - y = (3 : ℕ) • z
  rw [← ker, map_sub, sub_eq_zero]

def tripleReduction (hk : ∀ x, r x = 0 ↔ ∃ y : Λ, x = (3 : ℕ) • y) :
    Quotient (tripleRelation Λ) → T :=
  Quotient.lift r (fun x y h => (tripleEq r hk x y).mpr h)

include ker in
theorem tripleBijective (surj : Function.Surjective r) :
    Function.Bijective (tripleReduction r ker) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    exact Quotient.sound ((tripleEq r ker x y).mp h)
  · intro t
    obtain ⟨x, hx⟩ := surj t
    exact ⟨Quotient.mk (tripleRelation Λ) x, hx⟩

noncomputable def markedFiberEquiv {g : ℕ} [Module (ZMod 3) T]
    (hk : ∀ x, r x = 0 ↔ ∃ y : Λ, x = (3 : ℕ) • y)
    (surj : Function.Surjective r) (m : Marking g T) :
    Quotient (tripleRelation Λ) ≃ Standard g :=
  (Equiv.ofBijective (tripleReduction r hk) (tripleBijective r hk surj)).trans m.toEquiv.symm

include ker in
theorem markedFiberClass {g : ℕ} [Module (ZMod 3) T]
    (surj : Function.Surjective r) (m : Marking g T) (x : Λ) (v : Standard g) :
    markedFiberEquiv r ker surj m (Quotient.mk (tripleRelation Λ) x) = v ↔ r x = m v := by
  change m.symm (r x) = v ↔ r x = m v
  rw [← m.injective.eq_iff, m.apply_symm_apply]

end Q473Plus.Cad.LevelThree.A04Independent

