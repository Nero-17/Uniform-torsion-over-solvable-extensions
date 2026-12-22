import SearchLeaf19Exception
import SearchLeaf19Projection
import SearchLeafTree

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Infinite Ω]
    [IsAlgClosed Ω] {r p : ℕ}

theorem uniform_finite_query (q : Query K (Fin r ⊕ Fin p))
    (finite : ∀ z : Fin p → Ω, Finite {v : Fin r → Ω // holds id q (Sum.elim v z)}) :
    ∃ d : ℕ, ∀ z : Fin p → Ω,
      Nat.card {v : Fin r → Ω // holds id q (Sum.elim v z)} ≤ d := by
  choose b hb using fun k => query_exception (Ω := Ω) (coordinate_query q k)
  refine ⟨∏ k, b k, fun z => ?_⟩
  apply exception_grid {v : Fin r → Ω | holds id q (Sum.elim v z)}
    (Set.finite_coe_iff.mp (finite z)) b
  intro k
  obtain ⟨T,ht,hs⟩ := hb k z
  refine ⟨T,ht,fun x y hx hy => ?_⟩
  exact (coordinate_query_spec q k z x).symm.trans
    ((hs x y hx hy).trans (coordinate_query_spec q k z y))

theorem geometric_leaf (q : Query K (Fin r ⊕ Fin p))
    (finite : ∀ z : Fin p → Ω, Finite {v : Fin r → Ω // holds id q (Sum.elim v z)})
    (solve : Query K Empty → Bool)
    (correct : ∀ a, solve a = true ↔ holds id a (Empty.elim : Empty → Ω)) :
    ∃ d, solve (fibreLeaf (1 : K) q d) = true := by
  obtain ⟨d,hd⟩ := uniform_finite_query q finite
  exact ⟨d,fibreLeaf_complete id (1 : K) rfl solve correct q d
    (fun z => ⟨finite z,hd z⟩)⟩

#print axioms geometric_leaf
end Q473Plus.Effect.FiniteProof.Leaf19
