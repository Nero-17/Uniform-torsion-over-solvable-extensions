import Q473Plus.Effect.ProjectiveEquation
import Q473Plus.Effect.SectionScans
namespace Q473Plus.Effect.Payload
open scoped Pointwise

def equationCoeff (K : Type) [Field K] [Encodable K] (l m k r : ℕ) :=
  (Encodable.decode (α := (Fin (m+k) → Fin l) → K) r).getD 0

def equationPredicate (K : Type) [Field K] [Encodable K] {S : Type} [Field S]
    [Algebra K S] [DecidableEq S] {l : ℕ} (m : ℕ) (H : Fin l → S) (s : S)
    (q : Fin l) (p : ℕ × ℕ) :=
  decide (∑ w, equationCoeff K l m p.1 p.2 w • ∏ i, H (w i) = s * H q ^ p.1)

variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    (A : J → Subalgebra K S) (h t : J → Sˣ) {l m : ℕ}
    (H : Fin l → S × (∀ j, A j))

set_option maxHeartbeats 800000 in
theorem equationCheck_agrees [DecidableEq S] [Encodable K]
    (hh : ∀ i, H i ∈ tupleSpace A h t (1,0)) (q : Fin l) (hn : (H q).1 ≠ 0)
    (s : S × (∀ j, A j)) (hs : s ∈ tupleSpace A h t (m,0)) (nz : s.1 ≠ 0)
    (all : ∀ j, ∀ v : A j →ₐ[K] K, v (s.2 j) = 0)
    (reg : s.1 / (H q).1 ^ m ∈ Algebra.adjoin K (Set.range fun i => (H i).1 / (H q).1))
    (check : ℕ × ℕ → Bool)
    (eq : check = equationPredicate K m (fun i => (H i).1) s.1 q) :
    ∃ hit : ∃ p, check p = true,
      let p := pairScan check hit
      let result := projectiveEquation A h t H hh q hn s hs nz all reg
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
end Q473Plus.Effect.Payload

