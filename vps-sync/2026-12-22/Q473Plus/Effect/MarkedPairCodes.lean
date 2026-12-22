import Q473Plus.Effect.StdNormalRepresentative
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
set_option maxHeartbeats 3000000 in
theorem marked_pair_codes {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {m : ℕ} (S : StandardChart m) (c : ℕ → k) (hc : c 0 = 1)
    (P : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω))
    (Q : Ideal (MvPolynomial (Fin 1 × Fin (graphWidth m)) Ω))
    (hp : Cut P S.d S.q) (hq : Cut Q S.e S.t)
    {ι : Type} {p : ℕ} (idx : Fin S.matrix.p ⊕ ι ≃ Fin p) (mark : ι → Ω) :
    ∃ x : Fin p → Ω, x ∘ (idx ∘ Sum.inr) = mark ∧
      coneIdeal c S.matrix.data.eqX (x ∘ (idx ∘ Sum.inl)) = P ∧
      coneIdeal c S.matrix.data.graph (x ∘ (idx ∘ Sum.inl)) = Q := by
  obtain ⟨u,_,_,ex,ey⟩ := standard_representative c 0 hc S.matrix.slots P Q hp hq
  let x := Sum.elim u mark ∘ idx.symm
  have e : x ∘ (idx ∘ Sum.inl) = u := by funext i; simp [x]
  refine ⟨x,by funext i; simp [x],?_⟩
  change coneIdeal c S.matrix.data.eqX (x ∘ (idx ∘ Sum.inl) : Fin S.matrix.p → Ω) = P ∧
    coneIdeal c S.matrix.data.graph (x ∘ (idx ∘ Sum.inl) : Fin S.matrix.p → Ω) = Q
  exact e.symm ▸ (show coneIdeal c S.matrix.data.eqX u = P ∧
    coneIdeal c S.matrix.data.graph u = Q from ⟨ex,ey⟩)
end Q473Plus.Effect.RankTables.StandardChart
