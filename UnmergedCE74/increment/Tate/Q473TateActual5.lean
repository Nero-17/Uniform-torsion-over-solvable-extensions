import Q473TateFrameAction
import Q473TateDescent5
import Q473TateFrameCoordinates

namespace Q473Plus.Cad.LevelThree
open TateFrame

theorem actualThreeWeil {g : ℕ} {Γ P W : Type*} [Group Γ] [AddCommGroup P]
    [One W] [MulAction Γ W] (T : AddSubgroup P) [Module (ZMod 3) T]
    (torsion : ∀ x : P, x ∈ T ↔ (3 : ℕ) • x = 0)
    {K A L : Type*} [Field K] [Infinite K]
    [CommRing A] [Field L] [Algebra K A] [Algebra K L] [MulAction Γ L]
    (ρ : Γ →* (T ≃ₗ[ZMod 3] T))
    (e : Marking g T → (A →ₐ[K] L)) (he : Function.Injective e)
    (action : ∀ σ m a, e (conjugate ρ σ m) a = σ • e m a)
    (pair : T → T → W)
    (equiv : ∀ (σ : Γ) (a b : T), pair (ρ σ a) (ρ σ b) = σ • pair a b)
    (nd : fiberNondegenerate pair)
    (m : Marking g T) :
    letI := geometricAction ρ g
    ∃ f : Coordinates (Marking g T) L, (∀ σ : Γ, σ • f = f) ∧
      (∀ a : Change g, (∀ i : Change g,
        f.val (reframe (i * a) m) = f.val (reframe i m)) → a = 1) ∧
      (∃! c : Γ → Change g, (∀ σ, reframe (c σ) m = conjugate ρ σ m) ∧
        (∀ (σ : Γ) (i : Change g),
          f.val (reframe (i * c σ) m) = σ • f.val (reframe i m)) ∧
        c 1 = 1 ∧ (∀ σ τ, c (σ * τ) = c τ * c σ) ∧
        (∀ (σ : Γ) (x y : Standard g), frameWeilPullback pair m
          ((c σ).symm x) ((c σ).symm y) = σ • frameWeilPullback pair m x y) ∧
        (∀ σ : Γ, fiberNondegenerate (frameWeilPullback pair (conjugate ρ σ m)) ∧
          ∀ x y : Standard g, frameWeilPullback pair (conjugate ρ σ m) x y =
            σ • frameWeilPullback pair m x y)) ∧
      (∀ (σ : Γ) (a : P), (3 : ℕ) • a = 0 ↔
        ∃ x : Standard g, (conjugate ρ σ m x : P) = a) := by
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
  obtain ⟨f, fixed, reg, cocycle⟩ :=
    fixedCoordinatesWeilDescent (Γ := Γ) (G := Change g) (V := Standard g)
      e he action (commute ρ) free trans m (fun n => n) (MonoidHom.id (Change g))
      ρ (fun _ => rfl) (fun _ => rfl) pair equiv nd
  refine ⟨f, fixed, reg, cocycle, ?_⟩
  intro σ a
  rw [← torsion a]
  constructor
  · intro ha
    obtain ⟨x, hx⟩ := (conjugate ρ σ m).surjective ⟨a, ha⟩
    exact ⟨x, congrArg (fun t : T => (t : P)) hx⟩
  · rintro ⟨x, rfl⟩
    exact (conjugate ρ σ m x).property

end Q473Plus.Cad.LevelThree
