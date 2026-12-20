import AtlasSectionPointQuery
import AtlasSectionGlueParam
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query

theorem sectionQueriesOfCoordinates {K : Type} [Field K] [Algebra K ℂ]
    {b c m r : ℕ} (z : Fin c → ℂ)
    (E : List (Formula K (Fin b ⊕ Fin c))) (N : Formula K (Fin b ⊕ Fin c))
    (F : Fin r → List (Formula K (Fin m ⊕ Fin c)))
    (l s i j : Fin r → Fin m) (x : Fin b → ℂ)
    (hx : ∀ p ∈ E.map (specializeGraphParameter z), chartExpression x p = 0)
    (hne : chartExpression x (specializeGraphParameter z N) ≠ 0)
    (overlap : ∀ a (y : Fin m → ℂ),
      (∀ p ∈ (F a).map (specializeGraphParameter z), chartExpression y p = 0) →
      y (l a) * y (i a) = y (s a) * y (j a)) :
    Query.holds id (sectionPointQuery E N) z ∧
    ∀ a, Query.holds id (sectionGlueParam (F a) (l a) (s a) (i a) (j a)) z := by
  have same : algebraMap ℂ ℂ ∘ z = z := by funext a; simp
  constructor
  · have h := (sectionPointQuery_spec (Ω := ℂ) z E N).mpr ⟨x, hx, hne⟩
    rw [same] at h
    exact h
  intro a
  have h := sectionGlueParam_spec (Ω := ℂ) (F a) (l a) (s a) (i a) (j a) z
  rw [same, sectionGlueSingle_spec] at h
  apply h.mpr
  intro y hy
  apply overlap a y
  have aux (ps : List (Formula ℂ (Fin m))) :
      Query.holds id (vanishes ps) y ↔ ∀ p ∈ ps, chartExpression y p = 0 := by
    clear h hy
    induction ps <;> simp_all [vanishes, Query.holds, Test.holds, Formula.poly, expression_aeval]
  exact (aux _).mp hy
#print axioms sectionQueriesOfCoordinates
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
