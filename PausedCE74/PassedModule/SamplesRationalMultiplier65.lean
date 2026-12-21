import SearchLift19Complete
namespace Q473Plus.Effect.FiniteProof.Lift19
open scoped Classical

theorem rational_pool_multiplier65 {Y Z I : Type}
    (s : Finset ℕ) (D M : ℕ) (L : Y → Prop) (G child : ℕ → Y → Prop)
    (j : Z → Y) (hj : Function.Injective j) (act : I → Y → Y)
    (fixed : ∀ y, (∀ i, act i y = y) → y ∈ Set.range j)
    (stable : ∀ x ∈ s, ∀ y i, G x y → G x (act i y))
    (tests : (¬ ∃ f : Fin (D+1) → Y, Function.Injective f ∧ ∀ i, L (f i)) ∧
      (¬ ∃ x ∈ s, ¬ ∃ y, G x y) ∧
      (¬ ∃ x ∈ s, ∃ y z, G x y ∧ G x z ∧ y ≠ z) ∧
      (¬ ∃ x ∈ s, ∃ y, G x y ∧ ¬ (L y ∧ child x y)))
    (below : ∀ z, L (j z) → (s.filter (fun x => child x (j z))).card ≤ M) :
    s.card ≤ D * M := by
  classical
  obtain ⟨⟨fin,small⟩,unique,valid⟩ := (graph_tests_iff s D L G child).mp tests
  letI : Finite {y // L y} := fin
  letI := Fintype.ofFinite {y // L y}
  obtain ⟨assign,assigned⟩ := rational_assignment L
    (fun x : ↥s => G x.val) (fun z (x : ↥s) => child x.val (j z))
    j hj act fixed (fun x y i => stable _ x.property y i)
    (by rintro ⟨x,hx⟩; exact hx (unique _ x.property).exists)
    (by rintro ⟨x,y,z,hy,hz,ne⟩; exact ne ((unique _ x.property).unique hy hz))
    (fun x y hy => (valid _ x.property y hy).1)
    (fun x z hz => (valid _ x.property _ hz).2)
  let idx : ↥s → {y // L y} := fun x => ⟨j (assign x).val,(assign x).property⟩
  have bound : ∀ y : {y // L y}, (Finset.univ.filter (fun x : ↥s => idx x = y)).card ≤ M := by
    intro y
    by_cases hit : ∃ x, idx x = y
    · obtain ⟨x,rfl⟩ := hit

      refine le_trans ?_ (below (assign x).val (assign x).property)
      apply Finset.card_le_card_of_injOn (fun t : ↥s => t.val)
      · intro t ht
        have eq := (Finset.mem_filter.mp ht).2
        have e : j (assign t).val = j (assign x).val := congrArg Subtype.val eq
        exact Finset.mem_filter.mpr ⟨t.property, by simpa [e] using (assigned t).1⟩
      · exact Subtype.val_injective.injOn
    · have empty : Finset.univ.filter (fun x : ↥s => idx x = y) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        exact fun x hx => hit ⟨x,(Finset.mem_filter.mp hx).2⟩
      rw [empty,Finset.card_empty]
      exact Nat.zero_le M
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => bound y)
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.sum_const, smul_eq_mul] at hsum
  rw [Nat.card_eq_fintype_card] at small
  exact le_trans (by simpa using hsum : s.card ≤ Fintype.card {y // L y} * M)
    (Nat.mul_le_mul_right M small)

#print axioms rational_pool_multiplier65
end Q473Plus.Effect.FiniteProof.Lift19
