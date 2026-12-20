import AtlasSectionQuery19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L S : Type} [Field K] [Field L] [Field S] [Algebra K L] [Algebra L S] {c : ℕ}
def sectionFour19 (K : Type) (c : ℕ) : List (Formula K (Fin 4 ⊕ Fin c)) :=
  [.sub (.mul (.var (.inl 0)) (.var (.inl 2))) (.mul (.var (.inl 1)) (.var (.inl 3)))]
theorem sectionFour19_iff (z : Fin c → L) (y : Fin 4 → S) :
    Query.holds id (vanishes ((sectionFour19 K c).map (specializeGraphParameter z))) y ↔
      y 0 * y 2 = y 1 * y 3 := by
  have aux (ps : List (Formula L (Fin 4))) :
      Query.holds id (vanishes ps) y ↔ ∀ p ∈ ps, chartExpression y p = 0 := by
    induction ps <;> simp_all [vanishes, Query.holds, Test.holds, Formula.poly, expression_aeval]
  rw [aux]
  simp [sectionFour19, specializeGraphParameter, chartExpression, sub_eq_zero]
theorem sectionFour19_generic (z : Fin c → L) (a b h t : S) (cross : a * h = b * t) :
    ∃ y : Fin 4 → S,
      Query.holds id (vanishes ((sectionFour19 K c).map (specializeGraphParameter z))) y ∧
      y 0 = a ∧ y 1 = b ∧ y 2 = h ∧ y 3 = t := by
  refine ⟨![a,b,h,t], (sectionFour19_iff z _).mpr ?_,rfl,rfl,rfl,rfl⟩
  exact cross
theorem sectionFour19_glue [Algebra K ℂ] (z : Fin c → ℂ) :
    Query.holds id (sectionGlueParam (sectionFour19 K c) 0 1 2 3) z := by
  have same : algebraMap ℂ ℂ ∘ z = z := by funext a; simp
  have h := sectionGlueParam_spec (Ω := ℂ) (sectionFour19 K c) 0 1 2 3 z
  rw [same, sectionGlueSingle_spec] at h
  exact h.mpr (fun y hy => (sectionFour19_iff z y).mp hy)
#print axioms sectionFour19_generic
#print axioms sectionFour19_glue
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
