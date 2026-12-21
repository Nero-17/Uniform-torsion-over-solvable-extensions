import SearchLeaf19RootHit
import SamplesTreeCheckedRoot

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect.FiniteProof Q473Plus.Effect.FiniteProof.Leaf19
open Q473Plus.Effect.FiniteProof.Extend19 Q473Plus.Effect.Degree
open Atlas Atlas.Query

theorem zero_cut_checked_tree52 {K Ω J : Type} [Field K] [Field Ω] [Algebra K Ω]
    [Finite J] [Infinite Ω] [IsAlgClosed Ω] {d r : ℕ}
    (e : J × Fin d ≃ Fin r) (encK : ℕ → K)
    (E : List (EquationCode (Fin d ⊕ J × Fin d))) (g : EquationCode (Fin d ⊕ J × Fin d))
    (L : List (MvPolynomial J K))
    (hE : E.map (decodeEquation encK) = rootEquations L d)
    (hG : decodeEquation encK g = separableOpen K J d)
    (run : Query K Empty → Bool)
    (ok : ∀ q, run q = true ↔ Atlas.Query.holds (id : K → K) q (Empty.elim : Empty → Ω))
    (dim : ∀ a : Fin d → Ω, Ring.KrullDimLE 0
      (MvPolynomial (Option (J × Fin d)) Ω ⧸
        Ideal.span (fibre_equations (rootEquations L d) (separableOpen K J d) a))) :
    let chart := fun _ : Unit => rootQuery (0 : K) 1 encK e E g
    ∃ tree : SeedChartTree 1 run chart (),
      ∀ m, (cutRanked {p | p ∈ L} d).family.occurs m →
        m ≤ (FiniteProof.bound (readPlans (parseCode (chartCheck 1 run chart))) () tree.derives).val := by
  intro chart
  obtain ⟨b, yes⟩ := cutLeaf_hit e E g L encK hE hG run ok dim
  have tree : SeedChartTree 1 run chart () := .leaf () b yes
  refine ⟨tree, ?_⟩
  intro m occ
  have hit : chartOccurs (id : K → K) chart Ω () m :=
    cut_coords (Ω := Ω) (0 : K) 1 encK id rfl rfl e E g L hE hG occ
  exact tree.checkedRoot id rfl ok m hit

#print axioms zero_cut_checked_tree52
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
