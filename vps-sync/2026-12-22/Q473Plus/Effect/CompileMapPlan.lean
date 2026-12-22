import Q473Plus.Effect.PlanValid
import Q473Plus.Effect.AssignmentGate
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K L R D : Type} [Field K] [Field L] [CommRing R] [Algebra K R] [Algebra L R]
  [CommRing D] [Algebra L D] [DecidableEq R] [DecidableEq D] [Encodable L] [Encodable K]
  {a : Ranked K} {n m d p : ℕ} (C : SeedAtlas a n)
  (φ : C.R →ₐ[K] R) (r : Fin m → R) (full : Algebra.adjoin K (Set.range r) = ⊤)
  (E : List (Formula K (Fin m))) (α : L) (u : D) (x : Fin d → D)
  (span : Algebra.adjoin L (Set.range x) = ⊤) (y : Fin p → R)
  (G : Fin d → Formula L (Fin p))

def compileMapPlan : AffinePlan K C.m :=
  let z := fun i => chartExpression y (G i)
  let s := chartExpression z (localFormula x span u).val
  ⟨m,d,E,(affineEdgeData C φ r full E).2,
    (localFormula r full (algebraMap L R α)).val,(localFormula r full s).val,
    fun i => (localFormula r full (z i)).val⟩

theorem compileMapPlan_eq (σ : D →ₐ[L] R)
    (hg : ∀ i, σ (x i) = chartExpression y (G i)) :
    compileMapPlan C φ r full E α u x span y G =
      packPlan C φ σ.toRingHom r full E α u x := by
  have h : (fun i => chartExpression y (G i)) = fun i => σ (x i) :=
    (funext hg).symm
  unfold compileMapPlan packPlan
  rw [h]
  dsimp only
  rw [← ring_expression_map σ x,(localFormula x span u).property,← σ.commutes α]
  rfl
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
