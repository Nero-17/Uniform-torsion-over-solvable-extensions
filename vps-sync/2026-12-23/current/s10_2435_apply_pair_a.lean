import Mathlib

namespace Q473.LogPairA
noncomputable section
variable {K A M : Type*} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]

def dlog (D : Derivation K A M) : Aˣ →* Multiplicative M where
  toFun u := Multiplicative.ofAdd (((u⁻¹ : Aˣ) : A) • D (u : A))
  map_one' := by change Multiplicative.ofAdd _ = Multiplicative.ofAdd 0; simp
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    change (((u * v)⁻¹ : Aˣ) : A) • D ((u * v : Aˣ) : A) =
      ((u⁻¹ : Aˣ) : A) • D (u : A) + ((v⁻¹ : Aˣ) : A) • D (v : A)
    rw [mul_inv_rev, Units.val_mul, Units.val_mul, D.leibniz, smul_add,
      smul_smul, smul_smul, mul_assoc, Units.inv_mul, mul_one,
      mul_comm ((v⁻¹ : Aˣ) : A) ((u⁻¹ : Aˣ) : A), mul_assoc, Units.inv_mul,
      mul_one, add_comm]

variable {ι : Type*} [Fintype ι] (m : Matrix ι ι ℤ)

theorem log_row (D : Derivation K A M) (x : ι → Aˣ) (i : ι) :
    (dlog D (∏ j, x j ^ m i j)).toAdd =
      ∑ j, m i j • (dlog D (x j)).toAdd := by
  classical
  rw [map_prod]
  simp only [map_zpow]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; rfl
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    rw [← ih]
    rfl

variable [DecidableEq ι]
def logMatrix (K : Type*) [Field K] := (Int.castRingHom K).mapMatrix m

theorem log_entry (i j : ι) : logMatrix m K i j = (m i j : K) := rfl

theorem top_wedge (v : Matrix ι ι K) :
    (logMatrix m K * v).det = (m.det : K) * v.det := by
  rw [Matrix.det_mul]
  exact congrArg (fun z : K => z * v.det) ((Int.castRingHom K).map_det m).symm

theorem smooth_factor {σ : Type*} [Fintype σ] [DecidableEq σ]
    (v : Matrix (ι ⊕ σ) (ι ⊕ σ) K) :
    (Matrix.fromBlocks (logMatrix m K) 0 0 (1 : Matrix σ σ K) * v).det =
      (m.det : K) * v.det := by
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  exact congrArg (fun z : K => z * v.det) ((Int.castRingHom K).map_det m).symm

theorem nonvanishing [CharZero K] (h : m.det ≠ 0) :
    (logMatrix m K).det ≠ 0 := by
  rw [logMatrix, ← RingHom.map_det]
  change (m.det : K) ≠ 0
  exact_mod_cast h

end
end Q473.LogPairA
#print axioms Q473.LogPairA.log_row
#print axioms Q473.LogPairA.smooth_factor