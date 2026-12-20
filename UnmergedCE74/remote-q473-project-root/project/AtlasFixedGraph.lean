import AtlasOpenPointLift
import AtlasGraphCover
import AtlasGraphExpression


namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query

set_option maxHeartbeats 2500000 in
theorem fixedDominantGraph {K : Type} [Field K] [Algebra K ℂ]
    {A R : Type} [CommRing A] [CommRing R] [Algebra ℂ A] [Algebra ℂ R]
    {c n m : ℕ} (model : Query K (Fin c)) (z : Fin c → ℂ)
    (e : List (Formula K (Fin n ⊕ Fin c))) (f : List (Formula K (Fin m ⊕ Fin c)))
    (w : Formula K (Fin n ⊕ Fin c)) (g : Fin n → Formula K (Fin m ⊕ Fin c))
    (ok : Query.holds id model z)
    (coord : Fin n → A) (full : Algebra.adjoin ℂ (Set.range coord) = ⊤)
    (rel' : relations coord (e.map (specializeGraphParameter z)))
    (r : Fin m → R) (span : Algebra.adjoin ℂ (Set.range r) = ⊤)
    (src' : relations r (f.map (specializeGraphParameter z)))
    (σ : A →ₐ[ℂ] R)
    (rep : ∀ i, σ (coord i) = chartExpression r (specializeGraphParameter z (g i)))
    (u : A) (hw : chartExpression coord (specializeGraphParameter z w) = u)
    (live : ∃ x : A →ₐ[ℂ] ℂ, x u ≠ 0)
    (hit : ∀ x : A →ₐ[ℂ] ℂ, x u ≠ 0 → ∃ y : R →ₐ[ℂ] ℂ, y.comp σ = x) :
    coversPatch model (basicPatch e w) (vanishes f) (graphEqs g) z ∧
    mapsToTarget (vanishes e) (vanishes f) (graphEqs g) z := by
  constructor
  · exact coversPatch.ofComplexLift model z e w f g ok σ coord full rel' r span src' rep
      (by rw [hw]; exact live) (by rw [hw]; exact hit)
  · intro x hx
    have hz : algebraMap ℂ ℂ ∘ z = z := by funext i; simp
    have hs := vanishes_spec z x f
    rw [hz] at hs
    obtain ⟨v, hv⟩ := (algebra_assignment r span _ src' x).mp (hs.mp hx)
    have ht := vanishes_spec z (fun i => v (σ (coord i))) e
    have hgraph := graphEqs_spec z x (fun i => v (σ (coord i))) g
    rw [hz] at ht hgraph
    refine ⟨_, ht.mpr ((algebra_assignment coord full _ rel' _).mpr
      ⟨v.comp σ, fun _ => rfl⟩), hgraph.mpr ?_⟩
    intro i
    rw [rep, ring_expression_map, funext hv]

#print axioms fixedDominantGraph
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
