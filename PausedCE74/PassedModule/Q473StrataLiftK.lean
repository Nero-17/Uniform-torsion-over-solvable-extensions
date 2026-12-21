import Q473StrataLiftJ
import AtlasSourceAffinePair

namespace Q473Plus.Effect.FiniteProof.Strat22
open AlgebraicGeometry Topology Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked

theorem flatProjectionOpen21 {K : Type} [Field K] (G : GeometricFamily K)
    [Flat G.π] [LocallyOfFinitePresentation G.π] : IsOpenMap G.π :=
  G.π.isOpenMap

theorem denominatorSmoothLex21 {K S : Type} [Field K] [CommRing S]
    {G H : GeometricFamily K} (h : Good H) {s : ℕ}
    (small : s < (size G).1) (parent : H.B → G.B)
    (irr : ∀ b ∈ H.base, IrreducibleSpace ↥(G.π ⁻¹' {parent b}))
    (dim : ∀ b ∈ H.base, topologicalKrullDim ↥(G.π ⁻¹' {parent b}) ≤ s)
    (B : S) (chart : G.X → PrimeSpectrum S) (cont : Continuous chart)
    {m : ℕ} (smooth : SmoothOfRelativeDimension m G.π) (η : G.X) (nz : B ∉ (chart η).asIdeal)
    (ι : H.X → G.X) (emb : IsInducing ι)
    (overBase : ∀ y : H.X, G.π (ι y) = parent (H.π y))
    (closed : ∀ y ∈ H.total, B ∈ (chart (ι y)).asIdeal) :
    ∃ V : Set G.B, IsOpen V ∧ G.π η ∈ V ∧
      (∀ b ∈ V, ∃ y : G.X, G.π y = b ∧ B ∉ (chart y).asIdeal) ∧
      (parent '' H.base ⊆ V →
        (size H).1 < (size G).1 ∧ Prod.Lex (· < ·) (· < ·) (size H) (size G)) := by
  letI : SmoothOfRelativeDimension m G.π := smooth
  letI : Smooth G.π := smooth.smooth
  letI : Flat G.π := inferInstance
  letI : LocallyOfFinitePresentation G.π := inferInstance
  exact denominatorOpenLex21 h small parent irr dim B chart cont
    (flatProjectionOpen21 G) η nz ι emb overBase closed

#print axioms flatProjectionOpen21
#print axioms denominatorSmoothLex21
end Q473Plus.Effect.FiniteProof.Strat22


