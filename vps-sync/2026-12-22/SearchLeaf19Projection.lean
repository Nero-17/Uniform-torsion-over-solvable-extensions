import SearchLeaf
import NumericGrid

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {r p : ℕ}

def coordinate_query (q : Query K (Fin r ⊕ Fin p)) (k : Fin r) :
    Query K (Option (Fin p)) :=
  .some r (.both (rename (Sum.map id Option.some) q)
    (.atom (.zero (.sub (.var (.inl k)) (.var (.inr none))))))

theorem coordinate_query_spec (q : Query K (Fin r ⊕ Fin p)) (k : Fin r)
    (z : Fin p → Ω) (x : Ω) :
    holds id (coordinate_query q k) (fun i => Option.elim i x z) ↔
      x ∈ (fun v => v k) '' {v : Fin r → Ω | holds id q (Sum.elim v z)} := by
  simp only [coordinate_query,holds,holds_rename,Test.holds,Formula.poly,
    map_sub,MvPolynomial.aeval_X,sub_eq_zero,Set.mem_image,Set.mem_setOf_eq]
  apply exists_congr
  intro v
  have he : (Sum.elim v (fun i => Option.elim i x z)) ∘
      (Sum.map (id : Fin r → Fin r) Option.some) = Sum.elim v z := by
    funext a
    cases a <;> rfl
  rw [he]
  <;> rfl

theorem exception_grid [Infinite Ω]
    (S : Set (Fin r → Ω)) (h : S.Finite) (b : Fin r → ℕ)
    (cover : ∀ k, ∃ T : Finset Ω, T.card ≤ b k ∧
      ∀ x y : Ω, x ∉ T → y ∉ T →
        (x ∈ (fun v => v k) '' S ↔ y ∈ (fun v => v k) '' S)) :
    Nat.card ↥S ≤ ∏ k, b k := by
  classical
  choose T hcard hsame using cover
  have hsub : S ⊆ (↑(Fintype.piFinset T) : Set (Fin r → Ω)) := by
    intro v hv
    apply Fintype.mem_piFinset.mpr
    intro k
    obtain ⟨y,hy⟩ := ((h.image (fun w => w k)).union (T k).finite_toSet).exists_notMem
    by_contra hxt
    have hyt : y ∉ T k := fun ht => hy (Or.inr ht)
    exact hy (Or.inl ((hsame k (v k) y hxt hyt).mp ⟨v,hv,rfl⟩))
  change S.ncard ≤ _
  calc
    S.ncard ≤ (↑(Fintype.piFinset T) : Set (Fin r → Ω)).ncard :=
      Set.ncard_le_ncard hsub (Fintype.piFinset T).finite_toSet
    _ = ∏ k, (T k).card := by rw [Set.ncard_coe_finset,Fintype.card_piFinset]
    _ ≤ ∏ k, b k :=
      Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun k _ => hcard k)

#print axioms coordinate_query_spec
end Q473Plus.Effect.FiniteProof.Leaf19
