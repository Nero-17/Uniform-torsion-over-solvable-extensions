import Q473TateDescent4
import Q473TateFrameAction

namespace Q473Plus.Cad.TateFrame
open Fiber6

theorem equivariantDiagonal {G M L Γ : Type*} [Group G] [Group Γ]
    [MulAction G M] [MulAction Γ M] [MulAction Γ L]
    (free : ∀ (x : M) (g : G), g • x = x → g = 1)
    (trans : ∀ x y : M, ∃ g : G, g • x = y)
    (comm : ∀ (σ : Γ) (g : G) (x : M), σ • (g • x) = g • (σ • x))
    (m : M) :
    ∃ E : Quotient (diagonal M G L) ≃ Coordinates M L,
      ∀ (σ : Γ) (n : M) (w : G → L),
        E (orbit (σ • n) (fun i => σ • w i)) = σ • E (orbit n w) := by
  classical
  choose move hm using trans
  refine ⟨diagonalCoordinatesEquiv free move hm m, ?_⟩
  intro σ n w
  change Coordinates.mk (fun x => σ • w (move (σ • n) x)) =
    Coordinates.mk (fun x => σ • w (move n (σ⁻¹ • x)))
  congr 1
  funext x
  have h : move (σ • n) x = move n (σ⁻¹ • x) := by
    apply inv_mul_eq_one.mp
    apply free (σ • n)
    rw [mul_smul, ← comm, hm, smul_inv_smul]
    exact (congrArg (fun z => (move (σ • n) x)⁻¹ • z)
      (hm (σ • n) x).symm).trans (inv_smul_smul _ _)
  rw [h]

end Q473Plus.Cad.TateFrame

namespace Q473Plus.Cad.LevelThree
open Fiber6 TateFrame

theorem markingDiagonalEquivariant {g : ℕ} {T Γ L : Type*}
    [AddCommGroup T] [Module (ZMod 3) T] [Group Γ] [MulAction Γ L]
    (ρ : Γ →* (T ≃ₗ[ZMod 3] T)) (m : Marking g T) :
    letI : MulAction (Change g) (Marking g T) := frameAction
    letI : MulAction Γ (Marking g T) := geometricAction ρ g
    ∃ E : Quotient (diagonal (Marking g T) (Change g) L) ≃ Coordinates (Marking g T) L,
      ∀ (σ : Γ) (n : Marking g T) (w : Change g → L),
        E (orbit (conjugate ρ σ n) (fun i => σ • w i)) = σ • E (orbit n w) := by
  letI : MulAction (Change g) (Marking g T) := frameAction
  letI : MulAction Γ (Marking g T) := geometricAction ρ g
  have free (n : Marking g T) (a : Change g) (h : reframe a n = n) : a = 1 :=
    (levelThreeUniqueChange n n).unique h (by
      apply LinearEquiv.ext
      intro x
      rfl)
  exact equivariantDiagonal (Γ := Γ) (G := Change g) (L := L) free
    (fun n p => (levelThreeUniqueChange n p).exists) (commute ρ) m

end Q473Plus.Cad.LevelThree

namespace Q473Plus.Cad.LevelThree
open Fiber6 TateFrame

theorem markingFixedFiber {g : ℕ} {T Γ L : Type*}
    [AddCommGroup T] [Module (ZMod 3) T] [Group Γ] [MulAction Γ L]
    (ρ : Γ →* (T ≃ₗ[ZMod 3] T)) (m : Marking g T) :
    letI : MulAction (Change g) (Marking g T) := frameAction
    letI : MulAction Γ (Marking g T) := geometricAction ρ g
    ∃ E : Quotient (diagonal (Marking g T) (Change g) L) ≃ Coordinates (Marking g T) L,
      ∀ (n : Marking g T) (w : Change g → L),
        (∀ σ : Γ, σ • E (orbit n w) = E (orbit n w)) ↔
        ∀ σ : Γ, ∃! a : Change g, reframe a n = conjugate ρ σ n ∧
          ∀ i : Change g, w (i * a) = σ • w i := by
  letI : MulAction (Change g) (Marking g T) := frameAction
  letI : MulAction Γ (Marking g T) := geometricAction ρ g
  obtain ⟨E, he⟩ := markingDiagonalEquivariant (L := L) ρ m
  refine ⟨E, ?_⟩
  intro n w
  constructor
  · intro h σ
    have eq := E.injective ((h σ).symm.trans (he σ n w).symm)
    have rel : ∃ a : Change g, reframe a n = conjugate ρ σ n ∧
        ∀ i : Change g, w (i * a) = σ • w i := Quotient.exact eq
    obtain ⟨a, ha, hv⟩ := rel
    refine ⟨a, ⟨ha, hv⟩, ?_⟩
    intro b hb
    exact (levelThreeUniqueChange n (conjugate ρ σ n)).unique hb.1 ha
  · intro h σ
    rw [← he σ n w]
    apply congrArg E
    symm
    apply Quotient.sound
    exact (h σ).exists

end Q473Plus.Cad.LevelThree
