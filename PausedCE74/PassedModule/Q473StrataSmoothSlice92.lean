import Q473StrataReviewAB
import Q473StrataSmoothClosed90

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem smoothSliceDrop92 {k : Type} [Field k] (a : Ranked k) (ha : AtlasLocal a)
    [IsIntegral a.family.B] (V : a.family.X.Opens) (sm : Smooth (V.ι ≫ a.family.π))
    (W : a.family.B.Opens) (hW : genericPoint a.family.B ∈ W)
    (n : ℕ) (bound : topologicalKrullDim ↥a.family.B ≤ n) :
    ∃ D : a.family.B.Opens, D ≤ W ∧ genericPoint a.family.B ∈ D ∧
      Smooth (pullback.fst D.ι (V.ι ≫ a.family.π)) ∧
      topologicalKrullDim ↥((D : Set a.family.B)ᶜ) < n ∧
      ∀ x : a.family.X, a.family.π x ∈ W →
        (x ∈ V ∧ a.family.π x ∈ D) ∨ x ∉ V ∨ a.family.π x ∈ (D : Set a.family.B)ᶜ := by
  haveI := ha.t
  haveI := ha.π
  haveI := ha.compact
  haveI := ha.compactBase
  haveI : IsLocallyNoetherian a.family.B := LocallyOfFiniteType.isLocallyNoetherian a.family.t
  haveI : IsLocallyNoetherian a.family.X := LocallyOfFiniteType.isLocallyNoetherian a.family.π
  haveI : AlgebraicGeometry.IsNoetherian a.family.X := by constructor
  haveI : AlgebraicGeometry.IsNoetherian a.family.B := by constructor
  let G : GeometricFamily k := ⟨V.toScheme,a.family.B,V.ι ≫ a.family.π,a.family.t,
    a.family.base,Set.univ⟩
  haveI : Smooth G.π := sm
  haveI : NoetherianSpace G.X := V.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  obtain ⟨D,sub,mem,smooth,_,drop,_⟩ := retainedSmoothClosedDrop90 G W hW n bound
  refine ⟨D,sub,mem,smooth,drop,?_⟩
  intro x _
  by_cases hv : x ∈ V
  · by_cases hd : a.family.π x ∈ D
    · exact Or.inl ⟨hv,hd⟩
    · exact Or.inr (Or.inr hd)
  · exact Or.inr (Or.inl hv)

end Q473Plus.Effect.Payload.GeometricFamily.Ranked
