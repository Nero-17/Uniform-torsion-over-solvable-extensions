import AtlasSection23FractionQuery
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K R F : Type} [Field K] [Algebra K ℂ] [CommRing R] [IsDomain R]
    [Algebra ℂ R] [Field F] [Algebra ℂ F] [Algebra R F] [IsScalarTower ℂ R F]
    [IsFractionRing R F] {p c : ℕ}

theorem fractionOriginal24 (z : Fin c → ℂ) (E : List (Formula K (Fin p ⊕ Fin c)))
    (A : Fin p → Formula K (Fin p ⊕ Fin c)) (B P U D : Formula K (Fin p ⊕ Fin c))
    (x : Fin p → R) (full : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter z))) (y : Fin p → F)
    (hn : algebraMap R F (chartExpression x (specializeGraphParameter z B)) ≠ 0)
    (ha : ∀ i, y i * algebraMap R F (chartExpression x (specializeGraphParameter z B)) =
      algebraMap R F (chartExpression x (specializeGraphParameter z (A i))))
    (eq : algebraMap R F (chartExpression x (specializeGraphParameter z U)) =
      chartExpression y (specializeGraphParameter z P) *
        algebraMap R F (chartExpression x (specializeGraphParameter z D))) :
    Query.holds id (fractionQuery23 E A B P U D) z := by
  have pass := (fractionQuery23_iff (Ω := ℂ) z E A B P U D x full rel
    (IsFractionRing.injective R F) y hn ha).mpr eq
  have hz : algebraMap ℂ ℂ ∘ z = z := by funext j; simp
  rw [hz] at pass
  exact pass
#print axioms fractionOriginal24
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

