import Q473StrataSameI
import AtlasLocalIntegralTrees

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem sameClosureAffinePieces {k : Type} [Field k] (a : Ranked k) (ha : AtlasLocal a)
    (ih : ∀ c : Smaller rank a, AtlasLocal c.val → ∃ n, Tree c.val n)
    (piece : ∀ b : Ranked k, b.r = a.r → b.d = a.d →
      IsAffine b.family.B → LocallyOfFiniteType b.family.t → LocallyOfFiniteType b.family.π →
      IsAffine b.family.X → (∀ z, topologicalKrullDim ↥(b.family.π ⁻¹' {z}) < b.r) →
      AtlasLocal b → ∃ n, Tree b n) : ∃ n, Tree a n := by
  apply sameLocalClosureTrees a ha ih
  intro b hr hd hb dim _
  have := hb.t
  have := hb.π
  have := hb.aff
  have := hb.compact
  have nb : IsLocallyNoetherian b.family.B := LocallyOfFiniteType.isLocallyNoetherian b.family.t
  have nx : IsLocallyNoetherian b.family.X := LocallyOfFiniteType.isLocallyNoetherian b.family.π
  have ns : AlgebraicGeometry.IsNoetherian b.family.X := by constructor
  obtain ⟨I,fi,U,Z,total⟩ := hb.total
  obtain ⟨J,fj,V,W,base⟩ := hb.base
  obtain ⟨m,t,_⟩ := atlasLocalStepTrees b dim.le hb.toLocal U Z V W total base
    (fun c cr cd aff ft fp _ ax fib hc =>
      piece c (cr.trans hr) (cd.trans hd) aff ft fp ax fib hc)
  exact ⟨m,t⟩

#print axioms sameClosureAffinePieces
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
