import AtlasFixedGraph
import AtlasParamPull
import AtlasParamSum
import AtlasCoeffGraph
import AtlasSourcePull
import CommonHitCount

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4200

theorem hitGraph {K : Type} [Field K] [Algebra K ℂ]
    {A R : Type} [CommRing A] [IsDomain A] [CommRing R]
    [Algebra ℂ A] [Algebra ℂ R] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ R]
    {c b m : ℕ} (model : Query K (Fin c)) (z : Fin c → ℂ) (ok : Query.holds id model z)
    (E : List (Formula K (Fin b ⊕ Fin c)))
    (P : List (Formula K (Fin m))) (f : Formula K (Fin (m+c)))
    (coord : Fin b → A) (full : Algebra.adjoin ℂ (Set.range coord) = ⊤)
    (rel : relations coord (E.map (specializeGraphParameter z)))
    (r : Fin (m+1) → R) (span : Algebra.adjoin ℂ (Set.range r) = ⊤)
    (src : relations r ((sourceParamTable P f).map (specializeGraphParameter z)))
    (σ : A →ₐ[ℂ] R) (inj : Function.Injective σ) :
    ∃ (d : ℕ) (i : Fin c → Fin d) (y : Fin d → ℂ)
      (w : Formula K (Fin b ⊕ Fin d)) (g : Fin b → Formula K (Fin (m+1) ⊕ Fin d)),
      y ∘ i = z ∧
      (∀ j, σ (coord j) = chartExpression r (specializeGraphParameter y (g j))) ∧
      coversPatch (model.rename i) (basicPatch (E.map (fun p => p.relabel (Sum.map id i))) w)
        (vanishes (sourceParamTable P (sourceRelabel (m := m) i f))) (graphEqs g) y ∧
      mapsToTarget (vanishes (E.map (fun p => p.relabel (Sum.map id i))))
        (vanishes (sourceParamTable P (sourceRelabel (m := m) i f))) (graphEqs g) y := by
  obtain ⟨u, live, hit⟩ := Atlas.openPointLift σ inj
  obtain ⟨W, G, hw, hg⟩ := atlasGraphExpression coord full r span σ u
  obtain ⟨d, t, _, _, w, g, _, _, ew, eg⟩ := encodeComplexGraph K [] [] W G
  obtain ⟨y, i, j, hi, hj⟩ := parameterSum z t
  have rep (a : Fin b) : σ (coord a) =
      chartExpression r (specializeGraphParameter y ((g a).relabel (Sum.map id j))) := by
    rw [specializeGraphParameter_relabel, hj, eg a, hg a]
  refine ⟨c+d, i, y, w.relabel (Sum.map id j), fun a => (g a).relabel (Sum.map id j),
    hi, rep, ?_⟩
  apply fixedDominantGraph _ _ _ _ _ _ _ coord full _ r span _ σ rep u _ live hit
  · rw [holds_rename, hi]
    exact ok
  · rw [specializeGraphParameter_relabel_list, hi]
    exact rel
  · rw [sourceParamTable_relabel, hi]
    exact src
  · rw [specializeGraphParameter_relabel, hj, ew, hw]

#print axioms hitGraph
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
