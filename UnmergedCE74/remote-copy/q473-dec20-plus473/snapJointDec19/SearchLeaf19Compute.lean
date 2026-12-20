import SearchLeaf19RootHit

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Degree
variable {K Ω J : Type} [Field K] [Field Ω] [Algebra K Ω] {d r : ℕ}

def scanCut (test : ℕ → Bool) (hit : ∃ b, test b = true) : ℕ :=
  Nat.find hit

theorem scanCut_ok (test : ℕ → Bool) (hit : ∃ b, test b = true) :
    test (scanCut test hit) = true := Nat.find_spec hit

theorem cutLeaf_compute [Finite J] [Infinite Ω] [IsAlgClosed Ω]
    (enc : ℕ → K) (e : J × Fin d ≃ Fin r)
    (E : List (EquationCode (Fin d ⊕ J × Fin d))) (g : EquationCode (Fin d ⊕ J × Fin d))
    (L : List (MvPolynomial J K))
    (he : E.map (decodeEquation enc) = rootEquations L d)
    (hg : decodeEquation enc g = separableOpen K J d)
    (solve : Query K Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds id q (Empty.elim : Empty → Ω))
    (dim : ∀ a : Fin d → Ω, Ring.KrullDimLE 0
      (MvPolynomial (Option (J × Fin d)) Ω ⧸
        Ideal.span (fibre_equations (rootEquations L d) (separableOpen K J d) a))) :
    let test := runCutLeaf (0 : K) 1 enc e E g solve
    ∃ hit : (∃ b, test b = true),
      Degree.familyBound (cutRanked {p | p ∈ L} d).family (scanCut test hit) := by
  classical
  intro test
  have hit : ∃ b, test b = true := cutLeaf_hit e E g L enc he hg solve correct dim
  refine ⟨hit,?_⟩
  intro a ha
  let F := (cutRanked {p | p ∈ L} d).family
  have bnd (s : Finset (F.points a)) : s.card ≤ scanCut test hit :=
    cutLeaf_sound (0 : K) 1 enc id rfl rfl e E g L he hg solve correct
      (scanCut_ok test hit) (F.sample ha s Subtype.val Subtype.val_injective)
  have fin : Finite (F.points a) := by
    by_contra hf
    letI : Infinite (F.points a) := ⟨hf⟩
    obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq (F.points a) (scanCut test hit + 1)
    exact Nat.not_succ_le_self _ (hs ▸ bnd s)
  letI := Fintype.ofFinite (F.points a)
  exact ⟨fin,by simpa [Nat.card_eq_fintype_card,F] using bnd Finset.univ⟩

#print axioms cutLeaf_compute
end Q473Plus.Effect.FiniteProof.Leaf19
