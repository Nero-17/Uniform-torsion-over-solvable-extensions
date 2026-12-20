import IFrameOrbit
import Mathlib.AlgebraicGeometry.Scheme

open CategoryTheory AlgebraicGeometry

namespace Q473Plus.Cad

universe u
variable {G M L Γ : Type*} [Group G] [MulAction G M]
variable {X Y : Scheme.{u}}

def frameHomLift74 (f : M → (G → L) → (X ⟶ Y))
    (hinv : ∀ (g : G) (n : M) (w : G → L),
      f (g • n) (fun i => w (i * g)) = f n w) :
    frameOrbit53 G M L → (X ⟶ Y) :=
  Quot.lift (fun x : M × (G → L) => f x.1 x.2) (by
    intro x y h
    obtain ⟨g, hm, hw⟩ := h
    rw [hm, show x.2 = fun i => y.2 (i * g) from funext hw]
    exact hinv g y.1 y.2)

theorem frameHomUnique74 (f : M → (G → L) → (X ⟶ Y))
    (hinv : ∀ (g : G) (n : M) (w : G → L),
      f (g • n) (fun i => w (i * g)) = f n w) :
    ∃! F : frameOrbit53 G M L → (X ⟶ Y), ∀ n w, F (frameOrbitMap53 n w) = f n w := by
  refine ⟨frameHomLift74 f hinv, fun _ _ => rfl, ?_⟩
  intro F hF
  funext z
  refine Quot.inductionOn z ?_
  intro x
  exact hF x.1 x.2

variable [Group Γ] [MulAction Γ M] [MulAction Γ L] [MulAction Γ (X ⟶ Y)]

theorem frameHomEquivariant74
    (commute : ∀ (σ : Γ) (g : G) (m : M), σ • (g • m) = g • (σ • m))
    (F : frameOrbit53 G M L → (X ⟶ Y))
    (hF : ∀ (σ : Γ) (n : M) (w : G → L),
      F (frameOrbitMap53 (σ • n) (fun i => σ • w i)) = σ • F (frameOrbitMap53 n w)) :
    letI := frameOrbitAction53 (L := L) commute
    ∀ (σ : Γ) (z : frameOrbit53 G M L), F (σ • z) = σ • F z := by
  letI := frameOrbitAction53 (L := L) commute
  intro σ z
  refine Quot.inductionOn z ?_
  intro x
  exact hF σ x.1 x.2

theorem frameHomFixed74
    (commute : ∀ (σ : Γ) (g : G) (m : M), σ • (g • m) = g • (σ • m))
    (F : frameOrbit53 G M L → (X ⟶ Y))
    (hF : ∀ (σ : Γ) (n : M) (w : G → L),
      F (frameOrbitMap53 (σ • n) (fun i => σ • w i)) = σ • F (frameOrbitMap53 n w))
    (z : frameOrbit53 G M L) :
    letI := frameOrbitAction53 (L := L) commute
    (∀ σ : Γ, σ • z = z) → ∀ σ : Γ, σ • F z = F z := by
  letI := frameOrbitAction53 (L := L) commute
  intro hz σ
  exact (frameHomEquivariant74 commute F hF σ z).symm.trans (congrArg F (hz σ))

theorem frameHomFixedIff74
    (commute : ∀ (σ : Γ) (g : G) (m : M), σ • (g • m) = g • (σ • m))
    (F : frameOrbit53 G M L → (X ⟶ Y)) (inj : Function.Injective F)
    (hF : ∀ (σ : Γ) (n : M) (w : G → L),
      F (frameOrbitMap53 (σ • n) (fun i => σ • w i)) = σ • F (frameOrbitMap53 n w))
    (z : frameOrbit53 G M L) :
    letI := frameOrbitAction53 (L := L) commute
    (∀ σ : Γ, σ • z = z) ↔ ∀ σ : Γ, σ • F z = F z := by
  letI := frameOrbitAction53 (L := L) commute
  exact ⟨frameHomFixed74 commute F hF z, fun h σ =>
    inj ((frameHomEquivariant74 commute F hF σ z).trans (h σ))⟩

end Q473Plus.Cad
