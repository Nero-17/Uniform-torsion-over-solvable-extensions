import Q473Plus.Effect.SectionScans
import Q473Plus.Effect.TargetScan
namespace Q473Plus.Effect.Payload
open Filter

def targetCoeff (K J : Type) [Field K] [Encodable K] [Fintype J] [Encodable J]
    (l b a c k : ℕ) := (Encodable.decode
    (α := Fin l × (J × Fin l) → (Fin a → Fin (b+c) → Fin l) → K) k).getD 0

def targetPredicate (K : Type) [Field K] [Encodable K] {J S : Type} [Field S]
    [Algebra K S] [Fintype J] [Encodable J] [DecidableEq S] {l : ℕ}
    (b a : ℕ) (H : Fin l → S) (s : S) (T : J → S) (p : ℕ × ℕ) :=
  decide (∀ i j q,
    ∑ w, targetCoeff K J l b a p.1 p.2 (i,j,q) w • (∏ k, ∏ u, H (w k u)) =
      s * (H i * (T j * H q ^ p.1)^a))

variable {K S J : Type} [Field K] [Field S] [Algebra K S] [Fintype J] [Encodable J]
    {l b a : ℕ} [DecidableEq S] [Encodable K]

set_option maxHeartbeats 800000 in
theorem targetCheck_agrees (ha : 0 < a)
    (H : Fin l → S) (hn : ∀ i, H i ≠ 0) (s : S) (T : J → S)
    (reg : ∀ i j q, s * (H i * T j ^ a) / H q ^ (b*a) ∈
      Algebra.adjoin K ((fun z => z / H q) '' (Submodule.span K (Set.range H) : Set S)))
    (check : ℕ × ℕ → Bool) (eq : check = targetPredicate K b a H s T) :
    ∃ hit : ∃ p, check p = true,
      let p := pairScan check hit
      (targetScan ha H hn s T reg).1 = p.1 ∧
      HEq (targetScan ha H hn s T reg).2.val (targetCoeff K J l b a p.1 p.2) := by
  subst check
  have hit : ∃ p, targetPredicate K b a H s T p = true := by
    obtain ⟨c,hc⟩ := (target_products ha (Submodule.span K (Set.range H)) H
      (fun i => Submodule.subset_span ⟨i,rfl⟩) hn s T reg).exists
    simp_rw [target_words H _ rfl,← Fintype.range_linearCombination] at hc
    choose U hU using fun i j q => LinearMap.mem_range.mp (hc i j q)
    let data := fun z : Fin l × (J × Fin l) => U z.1 z.2.1 z.2.2
    refine ⟨(c,Encodable.encode data),?_⟩
    simp only [targetPredicate,targetCoeff,Encodable.encodek,Option.getD_some,decide_eq_true_eq]
    exact hU
  exact ⟨hit,rfl,HEq.rfl⟩
end Q473Plus.Effect.Payload
