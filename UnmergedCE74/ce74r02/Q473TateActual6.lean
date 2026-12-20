import Q473TateFrameAction
import Q473TateDescent6

namespace Q473Plus.Cad.LevelThree
open TateFrame
variable {g : ℕ} {T : Type*} [AddCommGroup T] [Module (ZMod 3) T] {Γ : Type*} [Group Γ]

theorem markingSectionActual6 {K A L : Type*} [Field K] [Infinite K]
    [CommRing A] [Field L] [Algebra K A] [Algebra K L] [MulAction Γ L]
    (ρ : Γ →* (T ≃ₗ[ZMod 3] T))
    (e : Marking g T → (A →ₐ[K] L)) (he : Function.Injective e)
    (action : ∀ σ m a, e (conjugate ρ σ m) a = σ • e m a)
    (m : Marking g T) :
    letI : MulAction (Change g) (Marking g T) := frameAction
    letI := geometricAction ρ g
    ∃ f : Coordinates (Marking g T) L, (∀ σ : Γ, σ • f = f) ∧
      (∀ a : Change g, (∀ i : Change g,
        f.val (reframe (i * a) m) = f.val (reframe i m)) → a = 1) ∧
      (∃! s : ∀ n : Marking g T, {w : Change g → L // Fiber6.orbit n w =
          Fiber6.orbit m (fun i : Change g => f.val (reframe i m))},
        (∀ (σ : Γ) (n : Marking g T) (i : Change g),
          (s (conjugate ρ σ n)).val i = σ • (s n).val i) ∧
        (∀ (a : Change g) (n : Marking g T) (i : Change g),
          (s (reframe a n)).val i = (s n).val (i * a))) := by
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
  exact fixedCoordinatesDescent6 (Γ := Γ) (G := Change g) e he action (commute ρ) free trans m

end Q473Plus.Cad.LevelThree

