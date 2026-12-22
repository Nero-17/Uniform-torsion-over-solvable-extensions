import Q473Plus.Effect.CommonSeed
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open AlgebraicGeometry Atlas MvPolynomial
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}
theorem seedFormulaReflection (C : SeedAtlas a n) {ι : Type}
    (L : IntermediateField K (AlgebraicClosure K)) (b : ι → L) (y : Fin C.m → L)
    (c : ι → AlgebraicClosure K) (z : Fin C.m → AlgebraicClosure K)
    (hc : ∀ i, L.val (b i) = c i) (hz : ∀ i, L.val (y i) = z i)
    (p : Formula ι (Fin C.m)) :
    MvPolynomial.eval z (p.poly c) = 0 ↔ MvPolynomial.eval y (p.poly b) = 0 := by
  have e : L.val (MvPolynomial.eval y (p.poly b)) = MvPolynomial.eval z (p.poly c) := by
    induction p <;> simp only [Formula.poly, eval_C, eval_X, map_sub, map_mul, map_add, *]
  rw [← e]
  exact ⟨fun h => L.val.injective (h.trans (map_zero L.val).symm),fun h => by rw [h,map_zero]⟩
#print axioms seedFormulaReflection
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
