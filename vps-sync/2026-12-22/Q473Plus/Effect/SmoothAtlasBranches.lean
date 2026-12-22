import Q473Plus.Effect.SmoothCountingBranches
import Q473Plus.Effect.RankedChartFamily
import Q473Plus.Effect.ResSmooth
import Q473Plus.Effect.OpenSquareDim
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 2000000
theorem smoothAtlasBranches {K : Type} [Field K] [CharZero K] (F : GeometricFamily K)
    [IsIntegral F.X] [IsIntegral F.B] [LocallyOfFiniteType F.t]
    [IsDominant F.π] [LocallyOfFinitePresentation F.π] [GeometricallyIntegral F.π]
    {d r : ℕ} (dim : topologicalKrullDim F.B ≤ d)
    (fib : ∀ (L : Type) [Field L] (x : Spec (CommRingCat.of L) ⟶ F.B),
      topologicalKrullDim ↥(pullback x F.π) ≤ r) :
    ∃ (U : F.X.Opens) (V : F.B.Opens) (e : U ≤ F.π ⁻¹ᵁ V) (A : Ranked K),
      A.family = F.openImage U V e ∧ A.rank = (r+1,d+1) ∧
      Smooth A.family.π ∧ GeometricallyIntegral A.family.π ∧
      (∀ n, ∃ C : SeedAtlas A n, C.chart ≫ (A.family.powers.q n ≫ A.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K C.R))) ∧
      topologicalKrullDim (F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩).B < d ∧
      (∀ b, topologicalKrullDim ↥((F.overHitComplement U V).π ⁻¹' {b}) < r) ∧
      ∀ a b c : ℕ,
      (∀ k, (F.closedRebase ⟨(V : Set F.B)ᶜ,V.isOpen.isClosed_compl⟩).occurs k → k ≤ a) →
      (∀ k, A.family.occurs k → k ≤ b) →
      (∀ k, (F.overHitComplement U V).occurs k → k ≤ c) →
      ∀ k, F.occurs k → k ≤ max a (b+c) := by
  obtain ⟨U,V,e,_,dv,sm,_,gi,bd,fd,count⟩ :=
    F.smoothCountingBranches dim (fieldFibreBound F fib)
  have ne : Nonempty V.toScheme := Set.nonempty_coe_sort.mpr dv.nonempty
  have ib : IsIntegral (F.openImage U V e).B := inferInstanceAs (IsIntegral V.toScheme)
  have ft : LocallyOfFiniteType (F.openImage U V e).t :=
    inferInstanceAs (LocallyOfFiniteType (V.ι ≫ F.t))
  have sp : Smooth (F.openImage U V e).π := Q473Open.resSmooth F.π U V e sm
  have dV : topologicalKrullDim (F.openImage U V e).B ≤ d :=
    V.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dim
  have ff (L : Type) [Field L] (x : Spec (CommRingCat.of L) ⟶ (F.openImage U V e).B) :
      topologicalKrullDim ↥(pullback x (F.openImage U V e).π) ≤ r :=
    (Q473Open.open_square_dim U.ι F.π (F.π.resLE V U e) V.ι
      (Scheme.Hom.resLE_comp_ι F.π e).symm x).trans (fib L (x ≫ V.ι))
  obtain ⟨A,eq,rank,charts⟩ := rankedChartFamily (F.openImage U V e) dV ff
  refine ⟨U,V,e,A,eq,rank,?_,?_,charts,bd,fd,?_⟩
  · rw [eq]; exact sp
  · rw [eq]; exact gi
  · rw [eq]; exact count
#print axioms smoothAtlasBranches
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
