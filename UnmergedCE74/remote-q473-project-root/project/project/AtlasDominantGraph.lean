import AtlasOpenPointLift
import AtlasGraphCover
import AtlasGraphExpression
import AtlasCoeffGraph

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query

set_option maxHeartbeats 2500000 in
theorem dominantGraph (K : Type) [Field K] [Algebra K ℂ]
    {A R : Type} [CommRing A] [IsDomain A] [CommRing R]
    [Algebra ℂ A] [Algebra ℂ R] [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ R]
    {n m : ℕ} (E : List (Formula ℂ (Fin n))) (F : List (Formula ℂ (Fin m)))
    (coord : Fin n → A) (full : Algebra.adjoin ℂ (Set.range coord) = ⊤)
    (rel : relations coord E)
    (r : Fin m → R) (span : Algebra.adjoin ℂ (Set.range r) = ⊤)
    (src : relations r F) (σ : A →ₐ[ℂ] R) (inj : Function.Injective σ) :
    ∃ (c : ℕ) (z : Fin c → ℂ) (e : List (Formula K (Fin n ⊕ Fin c)))
      (f : List (Formula K (Fin m ⊕ Fin c))) (w : Formula K (Fin n ⊕ Fin c))
      (g : Fin n → Formula K (Fin m ⊕ Fin c)),
      e.map (specializeGraphParameter z) = E ∧ f.map (specializeGraphParameter z) = F ∧
      (∀ i, σ (coord i) = chartExpression r (specializeGraphParameter z (g i))) ∧
      mapsToTarget (vanishes e) (vanishes f) (graphEqs g) z ∧
      ∀ model : Query K (Fin c), Query.holds id model z →
        coversPatch model (basicPatch e w) (vanishes f) (graphEqs g) z := by
  obtain ⟨u, live, hit⟩ := Atlas.openPointLift σ inj
  obtain ⟨W, G, hw, hg⟩ := atlasGraphExpression coord full r span σ u
  obtain ⟨c, z, e, f, w, g, he, hf, ew, eg⟩ := encodeComplexGraph K E F W G
  have rel' : relations coord (e.map (specializeGraphParameter z)) := he.symm ▸ rel
  have src' : relations r (f.map (specializeGraphParameter z)) := hf.symm ▸ src
  have rep : ∀ i, σ (coord i) = chartExpression r (specializeGraphParameter z (g i)) := by
    intro i
    rw [eg i, hg i]
  refine ⟨c,z,e,f,w,g,he,hf,rep,?_,?_⟩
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
  · intro model ok
    exact coversPatch.ofComplexLift model z e w f g ok σ coord full rel' r span src' rep
      (by rw [ew, hw]; exact live) (by rw [ew, hw]; exact hit)

#print axioms dominantGraph
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
