import Q473Plus.Effect.SymplecticOnto
namespace Q473Plus.Effect.RankTables
variable {n N : ℕ}
def symplecticMark (N : ℕ) : Fin n ⊕ Fin n → (Fin n → ZMod N × ZMod N) :=
  Sum.elim (fun i => Pi.single i (1,0)) (fun i => Pi.single i (0,1))
theorem symplecticMark_span (n N : ℕ) [NeZero N] :
    AddSubgroup.closure (Set.range (symplecticMark (n := n) N)) = ⊤ := by
  let H := AddSubgroup.closure (Set.range (symplecticMark (n := n) N))
  apply top_unique
  intro x _
  have part (i : Fin n) : Pi.single i (x i) ∈ H := by
    have f (j : Fin n ⊕ Fin n) : symplecticMark N j ∈ H :=
      AddSubgroup.subset_closure ⟨j,rfl⟩
    have eq : Pi.single i (x i) = (x i).1.val • symplecticMark N (.inl i) +
        (x i).2.val • symplecticMark N (.inr i) := by
      ext j <;> by_cases h : j = i <;> simp only [Pi.add_apply, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add] <;> simp [symplecticMark,h,nsmul_eq_mul]
    rw [eq]
    exact H.add_mem (H.nsmul_mem (f _) _) (H.nsmul_mem (f _) _)
  have eq : x = ∑ i, Pi.single i (x i) := by
    ext j <;> simp [Finset.sum_apply,Pi.single_apply]
  rw [eq]
  exact H.sum_mem (fun i _ => part i)
end Q473Plus.Effect.RankTables
