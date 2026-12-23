import Mathlib

namespace Q473.CE74

theorem short_coord_lt {J : Type*} [Fintype J] (ε : ℚ) (hε : 0 < ε)
    (v : J → ℕ) (hv : ε * ((∑ i, v i : ℕ) : ℚ) < 1) (k : J) :
    (v k : ℚ) < 1 / ε := by
  have hk : v k ≤ ∑ i, v i :=
    Finset.single_le_sum (f := v) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hc : (v k : ℚ) ≤ ((∑ i, v i : ℕ) : ℚ) := by exact_mod_cast hk
  apply (lt_div_iff₀ hε).mpr
  rw [mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hc hε.le) hv

theorem short_rays_finite {I : Type*} [Finite I] (J : I → Type*)
    [∀ i, Fintype (J i)] (P : ∀ i, (J i → ℕ) → Prop)
    (ε : ℚ) (hε : 0 < ε) :
    Finite (Σ i, {v : J i → ℕ // P i v ∧ ε * ((∑ k, v k : ℕ) : ℚ) < 1}) := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  haveI per (i : I) :
      Finite {v : J i → ℕ // P i v ∧ ε * ((∑ k, v k : ℕ) : ℚ) < 1} := by
    let box : {v : J i → ℕ // P i v ∧ ε * ((∑ k, v k : ℕ) : ℚ) < 1} →
        J i → Fin N := fun v k => ⟨v.val k, by
          have h := (short_coord_lt ε hε v.val v.property.2 k).trans hN
          exact_mod_cast h⟩
    apply Finite.of_injective box
    intro v w h
    apply Subtype.ext
    funext k
    exact congrArg Fin.val (congrFun h k)
  infer_instance

end Q473.CE74
#print axioms Q473.CE74.short_rays_finite
