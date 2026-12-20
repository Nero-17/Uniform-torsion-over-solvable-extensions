import AtlasSection24Orig
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K R F : Type} [Field K] [Algebra K ℂ] [CommRing R] [IsDomain R]
    [Algebra ℂ R] [Field F] [Algebra ℂ F] [Algebra R F] [IsScalarTower ℂ R F]
    [IsFractionRing R F] {b c r : ℕ}

theorem fractionPairOriginal25 (z : Fin c → ℂ) (E : List (Formula K (Fin b ⊕ Fin c)))
    (A : Fin r → Fin b → Formula K (Fin b ⊕ Fin c))
    (B P Q U V : Fin r → Formula K (Fin b ⊕ Fin c)) (D : Formula K (Fin b ⊕ Fin c))
    (x : Fin b → R) (full : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter z))) (y : Fin r → Fin b → F)
    (s : F) (nz : s ≠ 0)
    (hd : algebraMap R F (chartExpression x (specializeGraphParameter z D)) = s)
    (hn : ∀ j, algebraMap R F (chartExpression x (specializeGraphParameter z (B j))) ≠ 0)
    (ha : ∀ j i, y j i * algebraMap R F (chartExpression x (specializeGraphParameter z (B j))) =
      algebraMap R F (chartExpression x (specializeGraphParameter z (A j i))))
    (hp : ∀ j, algebraMap R F (chartExpression x (specializeGraphParameter z (U j))) =
      chartExpression (y j) (specializeGraphParameter z (P j)) * s)
    (hq : ∀ j, algebraMap R F (chartExpression x (specializeGraphParameter z (V j))) =
      chartExpression (y j) (specializeGraphParameter z (Q j)) * s) :
    algebraMap R F (chartExpression x (specializeGraphParameter z D)) ≠ 0 ∧
    (∀ j, Query.holds id (fractionQuery23 E (A j) (B j) (P j) (U j) D) z) ∧
    (∀ j, Query.holds id (fractionQuery23 E (A j) (B j) (Q j) (V j) D) z) := by
  refine ⟨fun h => nz (hd.symm.trans h), ?_, ?_⟩
  · intro j
    apply fractionOriginal24 z E (A j) (B j) (P j) (U j) D x full rel (y j) (hn j) (ha j)
    rw [hd]; exact hp j
  · intro j
    apply fractionOriginal24 z E (A j) (B j) (Q j) (V j) D x full rel (y j) (hn j) (ha j)
    rw [hd]; exact hq j
#print axioms fractionPairOriginal25
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
