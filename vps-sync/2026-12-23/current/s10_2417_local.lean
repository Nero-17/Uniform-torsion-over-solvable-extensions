import Mathlib
namespace Q473.CE74.Boundary2417
noncomputable section
open Complex
variable {r : ℕ}

abbrev punctured (r : ℕ) := {z : Fin r → ℂ // ∀ i, z i ≠ 0 ∧ ‖z i‖ < 1}


def circleTurn (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I))

theorem turn_norm (t : ℝ) : ‖circleTurn t‖ = 1 := by
  simp [circleTurn, Complex.norm_exp, ← mul_assoc]

set_option maxHeartbeats 1200000 in
def based (z : punctured r) (v : Fin r → ℕ) : Path z z where
  toFun t := ⟨fun i => z.val i * circleTurn t ^ v i, by
    intro i
    refine ⟨mul_ne_zero (z.property i).1 (pow_ne_zero _ (Complex.exp_ne_zero _)), ?_⟩
    rw [norm_mul, norm_pow, turn_norm, one_pow, mul_one]
    exact (z.property i).2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    exact continuous_const.mul (((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const).cexp.pow (v i))
  source' := by
    apply Subtype.ext
    funext i
    change z.val i * circleTurn 0 ^ v i = z.val i
    simp [circleTurn]
  target' := by
    apply Subtype.ext
    funext i
    change z.val i * circleTurn 1 ^ v i = z.val i
    simp [circleTurn, Complex.exp_two_pi_mul_I]

def unitVector (i : Fin r) : Fin r → ℕ := fun j => if i = j then 1 else 0

def meridian (z : punctured r) (i : Fin r) := based z (unitVector i)

def Primitive (v : Fin r → ℕ) : Prop :=
  v ≠ 0 ∧ ∀ a : ℕ, (∀ i, a ∣ v i) → a = 1

theorem primitive_unit (i : Fin r) : Primitive (unitVector i) := by
  constructor
  · intro h
    have hi := congrFun h i
    simp [unitVector] at hi
  · intro a h
    exact Nat.eq_one_of_dvd_one (by simpa [unitVector] using h i)

def winding (v : Fin r → ℕ) : Multiplicative (Fin r → ℤ) :=
  Multiplicative.ofAdd (fun i => (v i : ℤ))

theorem winding_decomposition (v : Fin r → ℕ) :
    winding v = ∏ i : Fin r, winding (unitVector i) ^ v i := by
  have split (s : Finset (Fin r)) :
      (∏ i ∈ s, winding (unitVector i) ^ v i).toAdd =
        ∑ i ∈ s, v i • (fun j => (unitVector i j : ℤ)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty]; rfl
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      have hp (n : ℕ) : (winding (unitVector i) ^ n).toAdd =
          n • (fun j => (unitVector i j : ℤ)) := by
        induction n with
        | zero => rw [pow_zero, zero_smul]; rfl
        | succ n hn =>
          rw [pow_succ, succ_nsmul, ← hn]
          rfl
      rw [← ih, ← hp]
      rfl
  apply Multiplicative.toAdd.injective
  rw [split]
  funext j
  change (v j : ℤ) = _
  simp [Finset.sum_apply, unitVector, nsmul_eq_mul]

variable {G : Type*} [Group G]
theorem local_monodromy (T : Multiplicative (Fin r → ℤ) →* G)
    (v : {v : Fin r → ℕ // Primitive v}) :
    (∀ i j : Fin r, Commute (T (winding (unitVector i))) (T (winding (unitVector j)))) ∧
    T (winding v.val) = T (∏ i : Fin r, winding (unitVector i) ^ v.val i) := by
  refine ⟨fun i j => (Commute.all _ _).map T, congrArg T (winding_decomposition _)⟩

end
end Q473.CE74.Boundary2417
