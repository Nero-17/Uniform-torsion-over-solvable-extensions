import Q473Plus.Effect.FieldDimension
import Q473Plus.Effect.StageDimension
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K : Type} [Field K] (F : GeometricFamily K)
theorem fieldFibreBound {r : ℕ}
    (dim : ∀ (L : Type) [Field L] (x : Spec (CommRingCat.of L) ⟶ F.B),
      topologicalKrullDim ↥(pullback x F.π) ≤ r) (b : F.B) :
    topologicalKrullDim ↥(F.π ⁻¹' {b}) ≤ r := by
  let x := F.B.fromSpecResidueField b
  let e : F.π.fiber b ≅ pullback x F.π := pullbackSymmetry F.π x
  rw [← IsHomeomorph.topologicalKrullDim_eq _ (F.π.fiberHomeo b).isHomeomorph,
      IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
  exact dim (F.B.residueField b) x

theorem rankedChartFamily [IsIntegral F.B] [LocallyOfFiniteType F.t]
    [Smooth F.π] [GeometricallyIntegral F.π] {d r : ℕ}
    (dim : topologicalKrullDim F.B ≤ d)
    (fib : ∀ (L : Type) [Field L] (x : Spec (CommRingCat.of L) ⟶ F.B),
      topologicalKrullDim ↥(pullback x F.π) ≤ r) :
    ∃ A : Ranked K, A.family = F ∧ A.rank = (r+1,d+1) ∧
      ∀ n, ∃ C : SeedAtlas A n, C.chart ≫ (A.family.powers.q n ≫ A.family.t) =
        Spec.map (CommRingCat.ofHom (algebraMap K C.R)) := by
  have base : topologicalKrullDim ↥F.base < ↑(d+1) :=
    lt_of_le_of_lt ((topologicalKrullDim_subspace_le _ _).trans dim) (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  have restricted (b : F.B) (_ : b ∈ F.base) :
      topologicalKrullDim ↥(Subtype.val ⁻¹' F.total : Set ↥(F.π ⁻¹' {b})) < ↑(r+1) :=
    lt_of_le_of_lt ((topologicalKrullDim_subspace_le _ _).trans (fieldFibreBound F fib b))
      (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  let A : Ranked K := ⟨F,r+1,d+1,base,restricted⟩
  refine ⟨A,rfl,rfl,fun n => ?_⟩
  exact finiteDimensionSeedAtlas A n (Nat.succ_pos _) (Nat.succ_pos _) dim
    (fun i _ => stageFibreDimension F r fib i)
#print axioms rankedChartFamily
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
