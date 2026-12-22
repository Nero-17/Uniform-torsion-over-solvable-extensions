import Q473Plus.Effect.RightRegular
import Q473Plus.Effect.ComputedDegree
namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport
variable {R : Type*} [Ring R] {k : ℕ}
    (D : Coordinates (1 : R) k) (C : (Matrix (Fin k) (Fin k) ℝ)ˣ)

noncomputable def regularMatrix (x : R) : Matrix (Fin k) (Fin k) ℝ :=
  C.val * ((D.action x).map (Int.castRingHom ℝ)) * C.inv

theorem regularMatrix_trace (x : R) :
    (regularMatrix D C x).trace = ((D.action x).trace : ℝ) := by
  exact (Matrix.trace_units_conj C _).trans
    (AddMonoidHom.map_trace (Int.castRingHom ℝ) (D.action x)).symm

theorem regularMatrix_add (x y : R) :
    regularMatrix D C (x+y) = regularMatrix D C x + regularMatrix D C y := by
  have ha : D.action (x+y) = D.action x + D.action y := map_add (actionHom D) x y
  have hm : (D.action (x+y)).map (Int.castRingHom ℝ) =
      (D.action x).map (Int.castRingHom ℝ) + (D.action y).map (Int.castRingHom ℝ) := by
    rw [ha]; ext; simp
  rw [regularMatrix, hm, mul_add, add_mul]
  rfl

theorem regularMatrix_mul (x y : R) :
    regularMatrix D C (x*y) = regularMatrix D C y * regularMatrix D C x := by
  have hm : (D.action (x*y)).map (Int.castRingHom ℝ) =
      (D.action y).map (Int.castRingHom ℝ) * (D.action x).map (Int.castRingHom ℝ) := by
    rw [action_product]
    exact map_mul (Int.castRingHom ℝ).mapMatrix _ _
  simp only [regularMatrix, hm, mul_assoc, ← mul_assoc C.inv C.val, C.inv_val, one_mul]

theorem regularMatrix_injective : Function.Injective (regularMatrix D C) := by
  intro x y h
  have he := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => C.inv * M * C.val) h
  simp only [regularMatrix, ← mul_assoc, C.inv_val, one_mul] at he
  have hc : D.action x = D.action y := by
    ext i j
    have e := congrArg (fun M : Matrix (Fin k) (Fin k) ℝ => M i j) he
    simpa using e
  have e := congrArg (fun M => D.decode (M *ᵥ D.encode 1)) hc
  simpa only [D.right, D.project, one_mul] using e

open scoped MatrixOrder in
theorem regular_transport (s : R →+ R) (G : Matrix (Fin k) (Fin k) ℝ)
    (pos : G.PosDef)
    (adj : ∀ x, ((D.action x).map (Int.castRingHom ℝ))ᵀ * G =
      G * ((D.action (s x)).map (Int.castRingHom ℝ))) :
    ∃ C : (Matrix (Fin k) (Fin k) ℝ)ˣ, ∀ x, regularMatrix D C (s x) = (regularMatrix D C x)ᴴ := by
  obtain ⟨M,hm⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pos.posSemidef.nonneg
  have hu : IsUnit M := isUnit_of_mul_isUnit_right (hm ▸ pos.isUnit : IsUnit (star M * M))
  obtain ⟨U,rfl⟩ := hu
  rw [star_eq_conjTranspose] at hm
  refine ⟨U,?_⟩
  intro x
  have e := adj x
  rw [hm, ← conjTranspose_eq_transpose_of_trivial] at e
  have h := congrArg (fun M => U.invᴴ * M * U.inv) e.symm
  have hi : U.invᴴ * U.valᴴ = 1 := by rw [← conjTranspose_mul, U.val_inv, conjTranspose_one]
  simp only [regularMatrix, conjTranspose_mul, mul_assoc] 
  simp only [← mul_assoc, hi, one_mul] at h
  simpa only [mul_assoc, U.val_inv, mul_one] using h

end Q473Plus.Effect.RankTables
