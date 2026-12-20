import SearchLeaf19Emit
import NumericGrid

namespace Q473Plus.Effect.FiniteProof.Leaf19
variable {Ω : Type} [Field Ω] [Infinite Ω] {l r : ℕ}

theorem projection_cover [DecidableEq Ω] (S : Set Ω) (fin : S.Finite)
    (p : Fin l → Polynomial Ω)
    (sig : ∀ x y, (∀ i, (p i).IsRoot x ↔ (p i).IsRoot y) → (x ∈ S ↔ y ∈ S)) :
    ∀ x ∈ S, x ∈ Finset.univ.biUnion (fun i => (p i).roots.toFinset) := by
  let T := Finset.univ.biUnion (fun i => (p i).roots.toFinset)
  obtain ⟨y, hy⟩ := (fin.union T.finite_toSet).exists_notMem
  intro x hx
  by_contra hxt
  have hyt : y ∉ T := fun h => hy (Or.inr h)
  apply hy
  apply Or.inl
  refine (sig x y ?_).mp hx
  intro i
  by_cases h : p i = 0
  · simp [h,Polynomial.IsRoot]
  · have inside (z : Ω) (hz : (p i).IsRoot z) : z ∈ T :=
      Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots h).mpr hz)⟩
    exact ⟨fun h₁ => (hxt (inside x h₁)).elim,fun h₂ => (hyt (inside y h₂)).elim⟩

theorem sign_grid_bound (S : Set (Fin r → Ω)) (fin : S.Finite)
    (p : Fin r → Fin l → Polynomial Ω) (B : Fin r → Fin l → ℕ)
    (hd : ∀ k i, (p k i).natDegree ≤ B k i)
    (sig : ∀ k x y, (∀ i, (p k i).IsRoot x ↔ (p k i).IsRoot y) →
      (x ∈ (fun v => v k) '' S ↔ y ∈ (fun v => v k) '' S)) :
    Nat.card ↥S ≤ ∏ k, ∑ i, B k i := by
  classical
  let T := fun k => Finset.univ.biUnion (fun i => (p k i).roots.toFinset)
  have sub : S ⊆ (↑(Fintype.piFinset T) : Set (Fin r → Ω)) := by
    intro v hv
    apply Fintype.mem_piFinset.mpr
    intro k
    exact projection_cover _ (fin.image (fun w => w k)) (p k) (sig k)
      (v k) ⟨v,hv,rfl⟩
  change S.ncard ≤ _
  calc
    S.ncard ≤ (↑(Fintype.piFinset T) : Set (Fin r → Ω)).ncard :=
      Set.ncard_le_ncard sub (Finset.finite_toSet _)
    _ = ∏ k, (T k).card := by rw [Set.ncard_coe_finset,Fintype.card_piFinset]
    _ ≤ ∏ k, ∑ i, B k i := by
      refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) ?_
      intro k _
      unfold T
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum ?_)
      intro i _
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' (p k i)).trans (hd k i))

theorem uniform_of_signs {X : Type} (P : X → (Fin r → Ω) → Prop)
    (finite : ∀ z, Finite {v // P z v})
    (p : X → Fin r → Fin l → Polynomial Ω) (B : Fin r → Fin l → ℕ)
    (hd : ∀ z k i, (p z k i).natDegree ≤ B k i)
    (sig : ∀ z k x y, (∀ i, (p z k i).IsRoot x ↔ (p z k i).IsRoot y) →
      (x ∈ (fun v => v k) '' {v | P z v} ↔ y ∈ (fun v => v k) '' {v | P z v})) :
    ∃ d : ℕ, ∀ z, Finite {v // P z v} ∧ Nat.card {v // P z v} ≤ d := by
  refine ⟨∏ k, ∑ i, B k i,fun z => ⟨finite z,?_⟩⟩
  exact sign_grid_bound {v | P z v} (Set.finite_coe_iff.mp (finite z))
    (p z) B (hd z) (sig z)

#print axioms uniform_of_signs
end Q473Plus.Effect.FiniteProof.Leaf19
