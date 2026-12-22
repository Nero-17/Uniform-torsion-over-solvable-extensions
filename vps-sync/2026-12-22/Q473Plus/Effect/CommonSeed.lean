import Q473Plus.Effect.ShrinkGenerated
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry Atlas
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

theorem commonSeedField (C : SeedAtlas a n) {ι : Type} [Finite ι]
    (c : ι → AlgebraicClosure K) (z : Fin C.m → AlgebraicClosure K) :
    ∃ L : IntermediateField K (AlgebraicClosure K), FiniteDimensional K L ∧
      ∃ (b : ι → L) (y : Fin C.m → L),
        (∀ i, L.val (b i) = c i) ∧ (∀ i, L.val (y i) = z i) ∧
        (∀ p : Formula K (Fin C.m), L.val (chartExpression y p) = chartExpression z p) ∧
        ((∀ p ∈ C.E, chartExpression z p = 0) ↔
          ∃ v : C.R →ₐ[K] L, ∀ i, v (C.x i) = y i) := by
  let t := Sum.elim c z
  let L := IntermediateField.adjoin K (Set.range t)
  have : Finite (Set.range t) := (Set.finite_range t).to_subtype
  have fd : FiniteDimensional K L := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  let b : ι → L := fun i => ⟨c i,IntermediateField.subset_adjoin K _ ⟨Sum.inl i,rfl⟩⟩
  let y : Fin C.m → L := fun i => ⟨z i,IntermediateField.subset_adjoin K _ ⟨Sum.inr i,rfl⟩⟩
  have hv (i) : L.val (y i) = z i := rfl
  have eval (p : Formula K (Fin C.m)) : L.val (chartExpression y p) = chartExpression z p := by
    induction p <;> simp only [chartExpression, AlgHom.commutes, map_add, map_mul, map_sub, *]
  refine ⟨L,fd,b,y,fun _ => rfl,hv,eval,?_⟩
  rw [← patch_points C.x C.full C.E C.rel y]
  exact forall_congr' fun p => forall_congr' fun _ => by
    rw [← eval]
    exact ⟨fun h => L.val.injective (h.trans (map_zero L.val).symm),fun h => by rw [h,map_zero]⟩
#print axioms commonSeedField
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
