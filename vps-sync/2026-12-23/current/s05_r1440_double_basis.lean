import s05_r1440_sat_double

noncomputable section
namespace Q473.CE74.SatReduce

variable {O : Type*} [AddCommGroup O] {i : ℕ} (p : ℕ)
    (b : Module.Basis (Fin i) ℤ O)

theorem coordinateReduction :
    ∃ e : (O ⧸ multiples O p) ≃ₗ[ZMod p] (Fin i → ZMod p),
      ∀ x : O, ∀ j, e ((multiples O p).mkQ x) j = (b.equivFun x j : ZMod p) := by
  let f : O →ₗ[ℤ] (Fin i → ZMod p) :=
    { toFun := fun x j => (b.equivFun x j : ZMod p)
      map_add' := by intros; funext j; simp
      map_smul' := by intros; funext j; simp [zsmul_eq_mul] }
  have hk : multiples O p ≤ LinearMap.ker f := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, map_smul]
    funext j
    simp [zsmul_eq_mul]
  let g := (multiples O p).liftQ f hk
  let r := AddMonoidHom.toZModLinearMap p g.toAddMonoidHom
  have hr (x : O) (j : Fin i) :
      r ((multiples O p).mkQ x) j = (b.equivFun x j : ZMod p) := rfl
  have inj : Function.Injective r := by
    intro u v huv
    have hz : r (u - v) = 0 := by rw [map_sub, huv, sub_self]
    apply sub_eq_zero.mp
    obtain ⟨x, hx⟩ := (multiples O p).mkQ_surjective (u - v)
    rw [← hx] at hz ⊢
    have div (j : Fin i) : (p : ℤ) ∣ b.equivFun x j := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      rw [← hr, hz]
      rfl
    choose y hy using div
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨b.equivFun.symm y, ?_⟩
    apply b.equivFun.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    funext j
    simpa [zsmul_eq_mul] using (hy j).symm
  have sur : Function.Surjective r := by
    intro u
    choose y hy using fun j => ZMod.intCast_surjective (u j)
    refine ⟨(multiples O p).mkQ (b.equivFun.symm y), ?_⟩
    funext j
    rw [hr, LinearEquiv.apply_symm_apply, hy]
  exact ⟨LinearEquiv.ofBijective r ⟨inj, sur⟩, hr⟩

def doubleIndex (n : ℕ) : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
  finSumFinEquiv.trans (finCongr (two_mul n).symm)

theorem double_basis :
    ∃ d : Module.Basis (Fin (2 * i)) (ZMod p)
        ((O ⧸ multiples O p) × (O ⧸ multiples O p)),
      (∀ j, d (doubleIndex i (Sum.inl j)) = ((multiples O p).mkQ (b j), 0)) ∧
      (∀ j, d (doubleIndex i (Sum.inr j)) = (0, (multiples O p).mkQ (b j))) := by
  obtain ⟨e, he⟩ := coordinateReduction p b
  let a := (Pi.basisFun (ZMod p) (Fin i)).map e.symm
  have ha (j : Fin i) : a j = (multiples O p).mkQ (b j) := by
    apply e.injective
    change e (e.symm (Pi.basisFun (ZMod p) (Fin i) j)) = _
    rw [LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
    funext k
    rw [he]
    by_cases h : k = j
    · subst k
      simp [Module.Basis.equivFun_apply]
    · simp [Module.Basis.equivFun_apply, h, Ne.symm h]
  refine ⟨(a.prod a).reindex (doubleIndex i), ?_, ?_⟩
  · intro j
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    simp [ha]
  · intro j
    rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply]
    simp [ha]

end Q473.CE74.SatReduce
#print axioms Q473.CE74.SatReduce.double_basis
