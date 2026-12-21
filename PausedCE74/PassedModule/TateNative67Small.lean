import TateNative58Degree
namespace Q473Plus.Cad.Fiber7
variable {U : Type} [Group U]
theorem smallByPerm67 (d : ℕ)
    (finite : ∀ n ≤ d, Finite (U →* Equiv.Perm (Fin n))) :
    {V : Subgroup U | V.FiniteIndex ∧ V.index ≤ d}.Finite := by
  classical
  letI (n : Fin (d+1)) : Finite (U →* Equiv.Perm (Fin n.val)) :=
    finite n.val (Nat.le_of_lt_succ n.isLt)
  let T := Σ n : Fin (d+1), (U →* Equiv.Perm (Fin n.val)) × Fin n.val
  let f : T → Subgroup U := fun t =>
    (MulAction.stabilizer (Equiv.Perm (Fin t.1.val)) t.2.2).comap t.2.1
  apply (Set.finite_range f).subset
  intro V hV
  letI : V.FiniteIndex := hV.1
  letI := Fintype.ofFinite (U ⧸ V)
  let e : (U ⧸ V) ≃ Fin V.index := Fintype.equivFinOfCardEq
    (by rw [← Nat.card_eq_fintype_card]; rfl)
  let ρ : U →* Equiv.Perm (Fin V.index) :=
    { toFun := fun g => e.symm.trans ((MulAction.toPerm g).trans e)
      map_one' := by
        apply Equiv.ext
        intro i
        change e ((1 : U) • e.symm i) = i
        rw [one_smul, Equiv.apply_symm_apply]
      map_mul' := by
        intro g h
        apply Equiv.ext
        intro i
        change e ((g*h) • e.symm i) = e (g • e.symm (e (h • e.symm i)))
        rw [Equiv.symm_apply_apply, mul_smul] }
  refine ⟨⟨⟨V.index, Nat.lt_succ_of_le hV.2⟩, ρ, e (QuotientGroup.mk (1 : U))⟩, ?_⟩
  apply SetLike.ext
  intro g
  change e (g • e.symm (e (QuotientGroup.mk (1 : U)))) =
    e (QuotientGroup.mk (1 : U)) ↔ g ∈ V
  rw [e.symm_apply_apply, e.injective.eq_iff]
  change (QuotientGroup.mk (g * 1) : U ⧸ V) = QuotientGroup.mk (1 : U) ↔ g ∈ V
  rw [mul_one, QuotientGroup.eq]
  simp

end Q473Plus.Cad.Fiber7
