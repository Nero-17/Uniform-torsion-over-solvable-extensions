import Q473StrataSameH
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 6000000
theorem sameSmoothProjectionOpen21 {k : Type} [Field k] [CharZero k]
    (a : Ranked k) (ha : AtlasLocal a) [IsIntegral a.family.B]
    {m : ℕ} (dense : Dense a.family.base) (refs : SchemeCitations)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ n, Tree c.val n)
    (gi : GeometricallyIntegral a.family.π)
    (sd : SmoothOfRelativeDimension m a.family.π)
    (fibre : ∀ x, topologicalKrullDim ↥(a.family.π ⁻¹' {x}) < a.r) :
    (∃ n, Tree a n) ∨ ∃ (V : a.family.B.Opens) (b : Ranked k),
      Nonempty V ∧ IsAffineOpen V ∧ b.family = a.family.rebase V.ι ∧
      b.r = a.r ∧ b.d = a.d ∧ AtlasLocal b ∧ GeometricallyIntegral b.family.π ∧
      SmoothOfRelativeDimension m b.family.π ∧ IsOpenMap b.family.π ∧
      (∀ n, Tree b n → ∃ q, Tree a (max n q)) := by
  rcases sameSmoothDenseDimension a ha dense refs ih gi sd fibre with done | more
  · exact Or.inl done
  obtain ⟨V,b,ne,aff,eq,hr,hd,hb,_,_,_,integral,rel,_,_,_,_,_,back⟩ := more
  have sm := rel.smooth
  exact Or.inr ⟨V,b,ne,aff,eq,hr,hd,hb,integral,rel,b.family.π.isOpenMap,back⟩
#print axioms sameSmoothProjectionOpen21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
