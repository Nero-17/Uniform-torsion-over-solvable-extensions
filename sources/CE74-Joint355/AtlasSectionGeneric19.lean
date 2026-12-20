import AtlasSectionClosureData
import AtlasSectionChartData
import Q473Plus.Effect.PatchRelations
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query CategoryTheory AlgebraicGeometry CategoryTheory.Limits
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200

private theorem transportVanishes19 {L T E : Type} [Field L] [Field T] [Field E]
    [Algebra L T] [Algebra L E] (ι : T →ₐ[L] E) {n : ℕ} (y : Fin n → T)
    (ps : List (Formula L (Fin n))) (hy : Query.holds id (vanishes ps) y) :
    Query.holds id (vanishes ps) (ι ∘ y) := by
  have aux {R : Type} [Field R] [Algebra L R] (x : Fin n → R)
      (qs : List (Formula L (Fin n))) :
      Query.holds id (vanishes qs) x ↔ ∀ p ∈ qs, chartExpression x p = 0 := by
    induction qs <;> simp_all [vanishes, Query.holds, Test.holds, Formula.poly, expression_aeval]
  apply (aux _ _).mpr
  intro p hp
  have hmap (v : Formula L (Fin n)) : chartExpression (ι ∘ y) v = ι (chartExpression y v) := by
    induction v <;> simp_all only [chartExpression, Function.comp_apply, map_add, map_mul,
      map_sub, AlgHom.commutes]
  rw [hmap, (aux y ps).mp hy p hp, map_zero]

noncomputable def SectionChartData.toClosure19
    {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    {L : Type} [Field L] [Algebra K L] {b c n r : ℕ}
    {H : Fin b → List (Formula L (Fin b))} [IsIntegral (equationTarget H)]
    {z : Fin c → L} {k : Fin b} {N : Formula K (Fin b ⊕ Fin c)}
    {F : Fin r → List (Formula K (Fin n ⊕ Fin c))} {l s p q : Fin r → Fin n}
    (d : SectionChartData H z k N F l s p q) :
    SectionClosureData H z k N F l s p q := by
  refine ⟨d.U, d.ne, d.idx, d.sub, d.i, d.ui, d.D, d.can, d.f, d.cover, d.hp, d.e, d.he, ?_⟩
  letI := baseField (equationBase H)
  let T := (equationTarget H).functionField
  let ι : T →ₐ[L] AlgebraicClosure T := IsScalarTower.toAlgHom L T (AlgebraicClosure T)
  dsimp only
  intro x hx hr
  obtain ⟨a, den, hd, ha⟩ := d.genericData x hx hr
  refine ⟨a, den, hd, ι, ?_⟩
  intro j
  obtain ⟨y, hy, hl, hs, hp, hq⟩ := ha j
  exact ⟨ι ∘ y, transportVanishes19 ι y _ hy, congrArg ι hl, congrArg ι hs,
    congrArg ι hp, congrArg ι hq⟩
#print axioms SectionChartData.toClosure19
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags


