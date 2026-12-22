import Q473Plus.Effect.PatchEquation
import Q473Plus.Effect.EquationCode
namespace Q473Plus.Effect.Payload
open scoped Pointwise
open Atlas
section
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    (A : J → Subalgebra K S) (h t : J → Sˣ) {l m : ℕ}
    (H : Fin l → S × (∀ j, A j))

set_option maxHeartbeats 800000 in
theorem patchEquationCheck_agrees [DecidableEq S] [Encodable K]
    (hh : ∀ i, H i ∈ tupleSpace A h t (1,0)) (q : Fin l) (hn : (H q).1 ≠ 0)
    (s : S × (∀ j, A j)) (hs : s ∈ tupleSpace A h t (m,0)) (nz : s.1 ≠ 0)
    (reg : s.1 / (H q).1 ^ m ∈ Algebra.adjoin K (Set.range fun i => (H i).1 / (H q).1))
    (check : ℕ × ℕ → Bool)
    (eq : check = equationPredicate K m (fun i => (H i).1) s.1 q) :
    ∃ hit : ∃ p, check p = true,
      let p := pairScan check hit
      let result := patchEquation A h t H hh q hn s hs nz reg
      (⟨result.1,result.2.val⟩ : Σ d : ℕ, (Fin d → Fin l) → K) =
        ⟨m+p.1,equationCoeff K l m p.1 p.2⟩ := by
  subst check
  have hit : ∃ p, equationPredicate K m (fun i => (H i).1) s.1 q p = true := by
    let V := Submodule.span K (Set.range fun i => (H i).1)
    have sub : Algebra.adjoin K (Set.range fun i => (H i).1 / (H q).1) ≤
        Algebra.adjoin K ((fun z => z / (H q).1) '' (V : Set S)) := by
      apply Algebra.adjoin_mono
      rintro _ ⟨i,rfl⟩
      exact ⟨_,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    obtain ⟨k,hk⟩ := (homogeneous_clearing V (Submodule.subset_span ⟨q,rfl⟩) hn _ _ (sub reg)).exists
    unfold V at hk
    rw [Submodule.span_pow,← word_range,← Fintype.range_linearCombination] at hk
    obtain ⟨C,hC⟩ := LinearMap.mem_range.mp hk
    refine ⟨(k,Encodable.encode C),?_⟩
    simp only [equationPredicate,equationCoeff,Encodable.encodek,Option.getD_some,decide_eq_true_eq]
    exact hC
  exact ⟨hit,rfl⟩
end

variable {K S J : Type} [Field K] [Field S] [Algebra K S] [DecidableEq S] [Encodable K]
    {l n : ℕ} (test : Formula K (Fin n) → Bool) (X : Fin l → FractionPair K n) (q : Fin l)
    (v : Fin n → S) (hz : ∀ p, test p = true ↔ chartExpression v p = 0)
    (A : J → Subalgebra K S) (h t : J → Sˣ) (H : Fin l → S × (∀ j, A j))
    (hh : ∀ i, H i ∈ tupleSpace A h t (1,0)) (hn : (H q).1 ≠ 0)
    (hx : ∀ i, representsFraction v (X i) (H i).1)
include hz hx in
theorem patchEquationBind {m : ℕ} (s : S × (∀ j, A j)) (hs : s ∈ tupleSpace A h t (m,0))
    (nz : s.1 ≠ 0)
    (reg : s.1 / (H q).1 ^ m ∈ Algebra.adjoin K (Set.range fun i => (H i).1 / (H q).1))
    (d : ℕ) (z : FractionPair K n) (e : d = m) (hc : representsFraction v z s.1) :
    ∃ hit : ∃ p, equationCheck test d X z q p = true,
      let out := patchEquation A h t H hh q hn s hs nz reg
      (⟨out.1,out.2.val⟩ : Σ k : ℕ, (Fin k → Fin l) → K) = equationOutput test d X z q hit := by
  subst d
  exact patchEquationCheck_agrees A h t H hh q hn s hs nz reg _
    (equationCheck_eq test m X z q v hz (fun i => (H i).1) s.1 hx hc)

end Q473Plus.Effect.Payload

