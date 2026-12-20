import AtlasSection22Cross
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L Ω R F : Type} [Field K] [Field L] [Field Ω] [CommRing R] [IsDomain R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] [Field F] {p c r : ℕ}

def pivotQuery25 (E : List (Formula K (Fin p ⊕ Fin c)))
    (H U V : Fin r → Formula K (Fin p ⊕ Fin c)) (D : Formula K (Fin p ⊕ Fin c)) :
    Query K (Fin c) :=
  sectionTests19 E (fun j => .sub (.mul (H j) (V j)) (.mul (U j) D))
    (fun _ : Fin 1 => D)

theorem pivotQuery25_iff (z : Fin c → L) (E : List (Formula K (Fin p ⊕ Fin c)))
    (H U V : Fin r → Formula K (Fin p ⊕ Fin c)) (D : Formula K (Fin p ⊕ Fin c))
    (x : Fin p → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter z)))
    (φ : R →+* F) (hφ : Function.Injective φ) (h : Fin r → F)
    (nz : ∀ j, φ (chartExpression x (specializeGraphParameter z (V j))) ≠ 0)
    (hv : ∀ j, h j * φ (chartExpression x (specializeGraphParameter z (V j))) =
      φ (chartExpression x (specializeGraphParameter z (U j)))) :
    Query.holds id (pivotQuery25 E H U V D) (algebraMap L Ω ∘ z) ↔
      φ (chartExpression x (specializeGraphParameter z D)) ≠ 0 ∧
      ∀ j, φ (chartExpression x (specializeGraphParameter z (H j))) =
        h j * φ (chartExpression x (specializeGraphParameter z D)) := by
  rw [pivotQuery25, sectionTests19_iff z _ _ _ x full rel]
  simp only [specializeGraphParameter, chartExpression, sub_eq_zero, forall_const]
  have dn : φ (chartExpression x (specializeGraphParameter z D)) ≠ 0 ↔
      chartExpression x (specializeGraphParameter z D) ≠ 0 := by
    rw [← map_zero φ, hφ.ne_iff]
  rw [dn, and_comm]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro j
  rw [← hφ.eq_iff, map_mul, map_mul, ← hv j, mul_right_comm (h j), mul_left_inj' (nz j)]
#print axioms pivotQuery25_iff
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

