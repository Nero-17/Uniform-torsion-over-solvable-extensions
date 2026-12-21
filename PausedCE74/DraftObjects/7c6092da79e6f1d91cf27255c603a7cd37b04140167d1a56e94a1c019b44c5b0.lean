import FiniteFrame53

namespace Q473Plus.Cad.LevelThree

abbrev Standard (g : ℕ) := Fin (2 * g) → ZMod 3
abbrev Change (g : ℕ) := Standard g ≃ₗ[ZMod 3] Standard g

variable {g : ℕ} {T : Type*} [AddCommGroup T] [Module (ZMod 3) T]
variable {Γ : Type*} [Group Γ]

/-- All geometric markings, with no fixed Weil form. -/
abbrev Marking (g : ℕ) (T : Type*) [AddCommGroup T] [Module (ZMod 3) T] :=
  Standard g ≃ₗ[ZMod 3] T

def reframe (a : Change g) (m : Marking g T) : Marking g T :=
  a.symm.trans m

def conjugate (ρ : Γ →* (T ≃ₗ[ZMod 3] T)) (σ : Γ) (m : Marking g T) :
    Marking g T := m.trans (ρ σ)

theorem commute (ρ : Γ →* (T ≃ₗ[ZMod 3] T)) (σ : Γ) (a : Change g)
    (m : Marking g T) :
    conjugate ρ σ (reframe a m) = reframe a (conjugate ρ σ m) := by
  apply LinearEquiv.ext
  intro x
  rfl

theorem change_mul (a b : Change g) (m : Marking g T) :
    reframe (a * b) m = reframe a (reframe b m) := by
  apply LinearEquiv.ext
  intro x
  rfl

theorem conjugate_mul (ρ : Γ →* (T ≃ₗ[ZMod 3] T)) (σ τ : Γ) (m : Marking g T) :
    conjugate ρ (σ * τ) m = conjugate ρ σ (conjugate ρ τ m) := by
  unfold conjugate
  rw [map_mul]
  rfl

theorem change_unique (m n : Marking g T) : ∃! a : Change g, reframe a m = n := by
  refine ⟨m.trans n.symm, ?_, ?_⟩
  · apply LinearEquiv.ext
    intro x
    change m (m.symm (n x)) = n x
    exact m.apply_symm_apply _
  · intro a ha
    apply LinearEquiv.ext
    intro x
    apply n.injective
    have hx := congrArg (fun u : Marking g T => u (a x)) ha
    change m (a.symm (a x)) = n (a x) at hx
    rw [a.symm_apply_apply] at hx
    change n (a x) = n (n.symm (m x))
    rw [n.apply_symm_apply]
    exact hx.symm

end Q473Plus.Cad.LevelThree
