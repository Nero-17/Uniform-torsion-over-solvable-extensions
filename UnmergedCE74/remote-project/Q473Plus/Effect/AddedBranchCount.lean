import Q473Plus.Effect.GeometricFamily
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
theorem count_branch_sum {K : Type} [Field K] (F : GeometricFamily K)
    {ι : Type} [Fintype ι] (G : ι → GeometricFamily K) (bound : ι → ℕ)
    (caps : ∀ i n, (G i).occurs n → n ≤ bound i)
    {b : Spec (CommRingCat.of K) ⟶ F.B} (hb : F.valid b)
    (cover : F.valid b → ∃ label : F.points b → ι, ∀ i, (∃ x, label x = i) →
      ∃ t, (G i).valid t ∧ Nonempty ({x // label x = i} ↪ (G i).points t)) :
    Finite (F.points b) ∧ Nat.card (F.points b) ≤ ∑ i, bound i := by
  classical
  obtain ⟨label,lift⟩ := cover hb
  have h (s : Finset (F.points b)) : s.card ≤ ∑ i, bound i := by
    rw [Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (f := label)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : ∃ x, label x = i
    · obtain ⟨t,ht,⟨e⟩⟩ := lift i hi
      apply caps i
      refine (G i).sample ht _ (fun x => e ⟨x.val,(Finset.mem_filter.mp x.property).2⟩) ?_
      intro x y he
      have eq := congrArg Subtype.val (e.injective he)
      exact Subtype.ext eq
    · push Not at hi
      simp [hi]
  have fin : Finite (F.points b) := by
    by_contra hf
    let : Infinite (F.points b) := ⟨hf⟩
    obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq (F.points b) ((∑ i, bound i) + 1)
    exact (Nat.not_succ_le_self _) (hs ▸ h s)
  let := Fintype.ofFinite (F.points b)
  exact ⟨fin,by simpa [Nat.card_eq_fintype_card] using h Finset.univ⟩
#print axioms count_branch_sum
end Q473Plus.Effect.Payload.GeometricFamily
