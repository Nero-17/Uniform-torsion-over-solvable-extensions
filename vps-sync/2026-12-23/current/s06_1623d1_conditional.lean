import Mathlib
namespace Q473.Surface1623d1

theorem inverse_multiple {V W : Type*} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] (f : V →ₗ[ℚ] W) (g : W →ₗ[ℚ] V)
    (n : ℤ) (hn : n ≠ 0) (h : ∀ v, g (f v) = (n : ℚ) • v)
    (k : ∀ w, f (g w) = (n : ℚ) • w) :
    ∃ e : V ≃ₗ[ℚ] W, (∀ v, e v = f v) ∧
      ∀ w, e.symm w = (n : ℚ)⁻¹ • g w := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  let e : V ≃ₗ[ℚ] W :=
    { f with
      invFun := fun w => (n : ℚ)⁻¹ • g w
      left_inv := fun v => by simp [h, smul_smul, hn']
      right_inv := fun w => by simp [map_smul, k, smul_smul, hn'] }
  exact ⟨e, fun _ => rfl, fun _ => rfl⟩

-- Flatten the matrix entries into the finite index type I.
theorem span_kernel {I : Type*} [Fintype I] (K : Submodule ℚ (I → ℚ))
    (B : Set (I → ℚ)) (hb : B ⊆ K)
    (basis : ∀ x ∈ K, (∀ i, ∃ z : ℤ, x i = (z : ℚ)) →
      x ∈ Submodule.span ℤ B) : Submodule.span ℚ B = K := by
  classical
  apply le_antisymm (Submodule.span_le.mpr hb)
  intro x hx
  let d := ∏ i, (x i).den
  have hd : 0 < d := Finset.prod_pos fun i _ => Rat.den_pos _
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hi : (d : ℚ) • x ∈ Submodule.span ℤ B := by
    apply basis _ (K.smul_mem _ hx)
    intro i
    obtain ⟨m, hm⟩ : (x i).den ∣ d :=
      Finset.dvd_prod_of_mem (fun j => (x j).den) (Finset.mem_univ i)
    refine ⟨(m : ℤ) * (x i).num, ?_⟩
    change (d : ℚ) * x i = _
    have he := (div_eq_iff (by exact_mod_cast (x i).den_ne_zero :
      ((x i).den : ℚ) ≠ 0)).mp (Rat.num_div_den (x i))
    rw [hm]
    push_cast
    rw [he]
    ring
  have sub : Submodule.span ℤ B ≤ (Submodule.span ℚ B).restrictScalars ℤ :=
    Submodule.span_le.mpr fun _ hy => Submodule.subset_span hy
  have hq : (d : ℚ) • x ∈ Submodule.span ℚ B := sub hi
  simpa [smul_smul, hd'] using (Submodule.span ℚ B).smul_mem (d : ℚ)⁻¹ hq

end Q473.Surface1623d1
