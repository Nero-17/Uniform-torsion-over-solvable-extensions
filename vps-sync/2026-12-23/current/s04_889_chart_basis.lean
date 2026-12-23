import Mathlib

namespace Q473.CE74.Chart889
open Module TensorProduct
variable {F H I : Type*} [Field F] [AddCommGroup H] [Module F H]

theorem chart_basis (b : Basis Unit F H) (x : I → H) (j : I) (hj : x j ≠ 0) :
    ∃ c : Basis Unit F H, c () = x j ∧
      IsUnit (b.repr (x j) ()) ∧
      (b.repr (x j) ())⁻¹ • x j = b () ∧
      c.repr (b ()) () = (b.repr (x j) ())⁻¹ ∧
      ∀ (d : ℕ) (v : TensorPower F d H) (k : Fin d → Unit),
        (Basis.piTensorProduct (fun _ : Fin d => c)).repr v k =
        (Basis.piTensorProduct (fun _ : Fin d => b)).repr v k /
          (b.repr (x j) ()) ^ d := by
  classical
  let a := b.repr (x j) ()
  have expand (y : H) : b.repr y () • b () = y := by
    simpa using b.sum_repr y
  have ha : a ≠ 0 := by
    intro h
    apply hj
    have he : a • b () = x j := expand _
    rw [h, zero_smul] at he
    exact he.symm
  have hu : ∀ i : Unit, IsUnit ((fun _ : Unit => a) i) :=
    fun _ => isUnit_iff_ne_zero.mpr ha
  let c := b.isUnitSMul (w := fun _ : Unit => a) hu
  have hc : c () = x j := by
    rw [show c () = a • b () from Basis.isUnitSMul_apply hu ()]
    exact expand _
  have inv : a⁻¹ • x j = b () := by
    calc
      _ = a⁻¹ • (a • b ()) := congrArg (fun z : H => a⁻¹ • z) (expand (x j)).symm
      _ = _ := inv_smul_smul₀ ha _
  have coord (y : H) (i : Unit) : c.repr y i = b.repr y i / a := by
    cases i
    have he : (b.repr y () / a) • c () = y := by
      rw [hc, div_eq_mul_inv, mul_smul, inv, expand]
    calc
      _ = c.repr ((b.repr y () / a) • c ()) () := congrArg (fun z => c.repr z ()) he.symm
      _ = _ := by simp
  refine ⟨c, hc, isUnit_iff_ne_zero.mpr ha, inv, ?_, ?_⟩
  · simpa [a] using coord (b ()) ()
  · intro d v k
    refine PiTensorProduct.induction_on v ?_ ?_
    · intro r f
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul,
        Basis.piTensorProduct_repr_tprod_apply, coord, Finset.prod_div_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (mul_div_assoc _ _ _).symm
    · intro u w hu' hw
      rw [map_add, Finsupp.add_apply, hu', hw, map_add (Basis.piTensorProduct (fun _ : Fin d => b)).repr u w, Finsupp.add_apply, add_div]

#print axioms chart_basis
end Q473.CE74.Chart889
