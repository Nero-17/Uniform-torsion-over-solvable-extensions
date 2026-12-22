import Q473Plus.Effect.TargetProducts
namespace Q473Plus.Effect
open Filter
variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Fintype J] [Encodable J]
    {l b a : ℕ}

def targetScan [DecidableEq S] [Encodable K] (ha : 0 < a)
    (H : Fin l → S) (hn : ∀ i, H i ≠ 0) (s : S) (T : J → S)
    (reg : ∀ i j q, s * (H i * T j ^ a) / H q ^ (b*a) ∈
      Algebra.adjoin K ((fun z => z / H q) '' (Submodule.span K (Set.range H) : Set S))) :
    Σ c : ℕ, {U : Fin l × (J × Fin l) → (Fin a → Fin (b+c) → Fin l) → K //
      ∀ i j q, ∑ w, U (i,j,q) w • (∏ k, ∏ u, H (w k u)) =
        s * (H i * (T j * H q ^ c)^a)} := by
  let coeff := fun (c k : ℕ) => (Encodable.decode
    (α := Fin l × (J × Fin l) → (Fin a → Fin (b+c) → Fin l) → K) k).getD 0
  let check := fun p : ℕ × ℕ => decide (∀ i j q,
    ∑ w, coeff p.1 p.2 (i,j,q) w • (∏ k, ∏ u, H (w k u)) =
      s * (H i * (T j * H q ^ p.1)^a))
  have hit : ∃ p, check p = true := by
    obtain ⟨c,hc⟩ := (target_products ha (Submodule.span K (Set.range H)) H
      (fun i => Submodule.subset_span ⟨i,rfl⟩) hn s T reg).exists
    simp_rw [target_words H _ rfl,← Fintype.range_linearCombination] at hc
    choose U hU using fun i j q => LinearMap.mem_range.mp (hc i j q)
    let data := fun z : Fin l × (J × Fin l) => U z.1 z.2.1 z.2.2
    refine ⟨(c,Encodable.encode data),?_⟩
    simp only [check,coeff,Encodable.encodek,Option.getD_some,decide_eq_true_eq]
    exact hU
  let sol := certificate Nat.unpair (fun ⟨i,k⟩ => ⟨Nat.pair i k,Nat.unpair_pair i k⟩) check hit
  exact ⟨sol.val.1,coeff sol.val.1 sol.val.2,of_decide_eq_true sol.property⟩
end Q473Plus.Effect
