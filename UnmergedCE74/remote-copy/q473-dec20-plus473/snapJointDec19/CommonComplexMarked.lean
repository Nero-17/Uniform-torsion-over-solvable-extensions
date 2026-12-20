import AtlasComplexExtend
import CommonMarkedAtlas
namespace Q473Plus.Effect.Atlas.Query
open Q473Plus.Effect.Payload CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {I : Type} [Fintype I] {b : ℕ} {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (g : X ⟶ projective I)
    [IsClosedImmersion (prod.lift π g)] [Smooth π] [GeometricallyIrreducible π]
    (e : Fin b ≃ I) (E : Fin b → List (Formula ℂ (Fin b)))
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

theorem complexMarkedAtlas (K : Type) [Field K] [Algebra K ℂ]
    (ref : SimmonsTowsner ℂ) (r : allPatchRelations π g e E) (i : Fin b)
    (x w : Fin b → ℂ) (k : Fin b)
    (hx : ∀ p ∈ E i, chartExpression x p = 0)
    (hw : ∀ p ∈ E i, chartExpression w p = 0) (hne : x k ≠ w k) :
    ∃ c : ℕ, ∃ z : Fin c → ℂ, ∃ T : Fin b → List (Formula K (Fin b ⊕ Fin c)),
    ∃ (G : Fin b → Fin b → Formula K (Fin b ⊕ Fin c))
      (B : ∀ j, Fin (T j).length → Fin (T j).length → Fin (T j).length →
        Formula K (Fin b ⊕ Fin c))
      (D : ∀ j, Fin b → Fin (T j).length → Formula K (Fin b ⊕ Fin c)),
      (∀ j, (T j).map (specializeGraphParameter z) = E j) ∧
      holds id (liveJacobianParam T G B D) z ∧ holds id (projectiveParam T i) z ∧
      ∃ l r : Fin b → Fin c, holds id (markedPair (T i) l r k) z := by

  obtain ⟨c,z,T,spec,extend⟩ := complexExtend π g e E K ref r i ⟨x,hx⟩
  obtain ⟨v,l,u,a,eq,points⟩ := markedAtlasExtension E T z spec i x w k hx hw hne
  obtain ⟨G,B,D,sm,pr⟩ := extend _ (Fin.castAdd (b+b)) v a
  exact ⟨_,v,fun j => (T j).map (fun p => p.relabel (Sum.map id (Fin.castAdd (b+b)))),
    G,B,D,eq,sm,pr,l,u,points⟩
#print axioms complexMarkedAtlas
end Q473Plus.Effect.Atlas.Query
