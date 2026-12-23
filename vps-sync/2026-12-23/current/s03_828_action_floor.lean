import s03_711a_conditional
import s03_828_conditional

noncomputable section
namespace Q473.ActionFloor828
open Q473.CE74.Quotient711a

variable {p : ℕ} [Fact p.Prime] {D : PadicInt p}
abbrev O (D : PadicInt p) := QuadraticAlgebra (PadicInt p) D 0
abbrev V (D : PadicInt p) := O D × O D

def orth (w x : V D) : Prop :=
  Algebra.trace (PadicInt p) (O D) (w.1 * x.2 - w.2 * x.1) = 0

variable (u v : (O D)ˣ) (L : ℕ)

def P (v : (O D)ˣ) (L : ℕ) : Submodule (PadicInt p) (V D) :=
  Submodule.span (PadicInt p) {z | z = (v.val, 0) ∨
    (∃ x : V D, orth (v.val, 0) x ∧ (p : PadicInt p)^(2*L) • x = z) ∨
    ∃ x : V D, (p : PadicInt p)^(2*(2*L)) • x = z}

def F (u v : (O D)ˣ) (L : ℕ) : Submodule (PadicInt p) (V D) :=
  Submodule.span (PadicInt p) {z | ∃ x ∈ P v L,
    u.val • block 1 0 0 0 x = z ∨ u.val • block 0 0 1 0 x = z}

theorem axis (y : O D) :
    (algebraMap (PadicInt p) (O D) ((p : PadicInt p)^(2*L)) * y, 0) ∈ P v L := by
  apply Submodule.subset_span
  refine Or.inr (Or.inl ⟨(y,0), ?_, ?_⟩)
  · simp [orth]
  · apply Prod.ext
    · exact Algebra.smul_def _ _
    · change (p : PadicInt p)^(2*L) • (0 : O D) = 0
      exact smul_zero _

private theorem first_mem (x : V D) (hx : x ∈ P v L) :
    u.val • block 1 0 0 0 x ∈ F u v L := by
  apply Submodule.subset_span
  exact ⟨x, hx, Or.inl rfl⟩

private theorem second_mem (x : V D) (hx : x ∈ P v L) :
    u.val • block 0 0 1 0 x ∈ F u v L := by
  apply Submodule.subset_span
  exact ⟨x, hx, Or.inr rfl⟩

private theorem floor_of_axes {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (U : Aˣ) (c : R) (S T : Submodule R (A × A))
    (haxis : ∀ y : A, (algebraMap R A c * y, 0) ∈ S)
    (hfirst : ∀ x ∈ S, U.val • block 1 0 0 0 x ∈ T)
    (hsecond : ∀ x ∈ S, U.val • block 0 0 1 0 x ∈ T)
    (z : A × A) : c • z ∈ T := by
  let t := algebraMap R A c
  have h₁ := hfirst _ (haxis ((↑(U⁻¹) : A) * z.1))
  have h₂ := hsecond _ (haxis ((↑(U⁻¹) : A) * z.2))
  have h := T.add_mem h₁ h₂
  rw [bottom U (algebraMap R A c) z.1 z.2] at h
  have eq : c • z = (t * z.1, t * z.2) :=
    Prod.ext (Algebra.smul_def c z.1) (Algebra.smul_def c z.2)
  rw [eq]
  exact h

theorem floor_mem (z : V D) : (p : PadicInt p)^(2*L) • z ∈ F u v L :=
  floor_of_axes u ((p : PadicInt p)^(2*L)) (P v L) (F u v L)
    (axis v L) (first_mem u v L) (second_mem u v L) z

theorem scalar (r : ℕ) (a : PadicInt p)
    (ha : (p : PadicInt p)^(r+2*L) ∣ a - 1) (x : V D) (hx : x ∈ P v L) :
    ∃ y ∈ F u v L, a • x - x = (p : PadicInt p)^r • y :=
  (Q473.Scalar828.scalar_difference (P v L) ⊤ (F u v L) (p : PadicInt p)
    r (2*L) le_top (fun y _ => floor_mem u v L y) a ha x hx).2

end Q473.ActionFloor828
