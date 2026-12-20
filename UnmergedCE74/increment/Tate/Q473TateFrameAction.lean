import Q473Tate1
import Q473Tate2
import Q473TateFrameCoordinates

namespace Q473Plus.Cad.LevelThree
open TateFrame

variable {g : ℕ} {T : Type*} [AddCommGroup T] [Module (ZMod 3) T]
  {Γ : Type*} [Group Γ]

def frameAction : MulAction (Change g) (Marking g T) where
  smul := reframe
  one_smul m := by
    apply LinearEquiv.ext
    intro x
    rfl
  mul_smul := change_mul

def geometricAction (ρ : Γ →* (T ≃ₗ[ZMod 3] T)) (g : ℕ) :
    MulAction Γ (Marking g T) where
  smul := conjugate ρ
  one_smul m := by
    change conjugate ρ 1 m = m
    unfold conjugate
    rw [map_one]
    apply LinearEquiv.ext
    intro x
    rfl
  mul_smul := conjugate_mul ρ

theorem markingCoordinates {K A L : Type*} [Field K] [Infinite K]
    [CommRing A] [Field L] [Algebra K A] [Algebra K L] [MulAction Γ L]
    (ρ : Γ →* (T ≃ₗ[ZMod 3] T))
    (e : Marking g T → (A →ₐ[K] L)) (he : Function.Injective e)
    (action : ∀ σ m a, e (conjugate ρ σ m) a = σ • e m a)
    (m : Marking g T) :
    letI := geometricAction ρ g
    ∃ f : Coordinates (Marking g T) L, (∀ σ : Γ, σ • f = f) ∧
      (∀ a : Change g, (∀ i : Change g,
        f.val (reframe (i * a) m) = f.val (reframe i m)) → a = 1) ∧
      (∃! c : Γ → Change g, (∀ σ, reframe (c σ) m = conjugate ρ σ m) ∧
        (∀ (σ : Γ) (i : Change g),
          f.val (reframe (i * c σ) m) = σ • f.val (reframe i m)) ∧
        c 1 = 1 ∧ (∀ σ τ, c (σ * τ) = c τ * c σ)) := by
  classical
  letI : MulAction (Change g) (Marking g T) := frameAction
  letI : MulAction Γ (Marking g T) := geometricAction ρ g
  have trans (u v : Marking g T) : ∃ a : Change g, reframe a u = v :=
    (levelThreeUniqueChange u v).exists
  have free (u : Marking g T) (a : Change g) (h : reframe a u = u) : a = 1 :=
    (levelThreeUniqueChange u u).unique h (by
      apply LinearEquiv.ext
      intro x
      rfl)
  letI : Finite (Change g) := Finite.of_injective
    (fun a : Change g => (a : Standard g → Standard g))
    (fun _ _ h => LinearEquiv.ext (congrFun h))
  letI : Finite (Marking g T) := Finite.of_surjective
    (fun a : Change g => reframe a m) (fun n => trans m n)
  exact fixedCoordinates (Γ := Γ) (G := Change g) e he action (commute ρ) free trans m

end Q473Plus.Cad.LevelThree
