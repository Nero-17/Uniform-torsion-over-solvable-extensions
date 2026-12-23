import Mathlib

namespace Q473.S07L1912

theorem conjugate_bound {L K G V : Type*} [Field L] [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {r g : ℕ} (χ : G → L) (gen : Subfield.closure (Set.range χ) = ⊤)
    (σ : Fin r → L →+* K) (distinct : Function.Injective σ)
    (T : G → Module.End K V) (v : Fin r → V) (nz : ∀ i, v i ≠ 0)
    (eigen : ∀ i x, T x (v i) = σ i (χ x) • v i)
    (dim : Module.finrank K V = 2 * g) :
    Function.Injective (fun i x => σ i (χ x)) ∧ LinearIndependent K v ∧ r ≤ 2 * g := by
  classical
  have sep : Function.Injective (fun i x => σ i (χ x)) := by
    intro i j h
    let E : Subfield L := {
      carrier := {a | σ i a = σ j a}
      zero_mem' := by change σ i 0 = σ j 0; simp
      one_mem' := by change σ i 1 = σ j 1; simp
      add_mem' := by
        intro a b ha hb
        exact (map_add (σ i) _ _).trans ((congrArg₂ (· + ·) ha hb).trans (map_add (σ j) _ _).symm)
      mul_mem' := by
        intro a b ha hb
        exact (map_mul (σ i) _ _).trans ((congrArg₂ (· * ·) ha hb).trans (map_mul (σ j) _ _).symm)
      neg_mem' := by
        intro a ha
        exact (map_neg (σ i) _).trans ((congrArg Neg.neg ha).trans (map_neg (σ j) _).symm)
      inv_mem' := by
        intro a ha
        exact (map_inv₀ (σ i) _).trans ((congrArg Inv.inv ha).trans (map_inv₀ (σ j) _).symm) }
    have he : Subfield.closure (Set.range χ) ≤ E := by
      apply Subfield.closure_le.mpr
      rintro _ ⟨x, rfl⟩
      exact congrFun h x
    rw [gen] at he
    apply distinct
    apply RingHom.ext
    intro a
    exact he (show a ∈ (⊤ : Subfield L) from trivial)
  have li : LinearIndependent K v := by
    apply linearIndependent_iff'.mpr
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      intro c hc
      rw [Finset.sum_insert ha] at hc
      have old : ∀ i ∈ s, c i = 0 := by
        intro i hi
        have hia : i ≠ a := by rintro rfl; contradiction
        obtain ⟨x, hx⟩ : ∃ x, σ i (χ x) ≠ σ a (χ x) := by
          by_contra! hn
          exact hia (sep (funext hn))
        let D : Module.End K V := T x - σ a (χ x) • LinearMap.id
        have hd : ∀ j, D (c j • v j) = (c j * (σ j (χ x) - σ a (χ x))) • v j := by
          intro j
          rw [map_smul]
          simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
            eigen, sub_smul, mul_smul]
        have ht := congrArg D hc
        simp only [map_add, map_sum, hd, sub_self, mul_zero, zero_smul, zero_add, map_zero] at ht
        exact (mul_eq_zero.mp (ih (fun j => c j * (σ j (χ x) - σ a (χ x))) ht i hi)).resolve_right
          (sub_ne_zero.mpr hx)
      intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · subst i
        have z : ∑ j ∈ s, c j • v j = 0 :=
          Finset.sum_eq_zero fun j hj => by rw [old j hj, zero_smul]
        rw [z, add_zero] at hc
        exact (smul_eq_zero.mp hc).resolve_right (nz a)
      · exact old i h
  refine ⟨sep, li, ?_⟩
  simpa [dim] using li.fintype_card_le_finrank

end Q473.S07L1912
