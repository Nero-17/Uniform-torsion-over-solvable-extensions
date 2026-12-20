import AtlasSection23Subst
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
set_option maxHeartbeats 1500000
variable {K L Ω R F : Type} [Field K] [Field L] [Field Ω] [CommRing R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] [Field F] [Algebra L F] [Algebra R F]
    [IsScalarTower L R F] {p c : ℕ}

theorem fractionEvalMap23 (z : Fin c → L) (x : Fin p → R)
    (P : Formula K (Fin p ⊕ Fin c)) :
    algebraMap R F (chartExpression x (specializeGraphParameter z P)) =
      chartExpression (algebraMap R F ∘ x) (specializeGraphParameter z P) := by
  induction P with
  | coeff a => simp [specializeGraphParameter, chartExpression, IsScalarTower.algebraMap_apply L R F]
  | var i => cases i <;> simp [specializeGraphParameter, chartExpression,
      IsScalarTower.algebraMap_apply L R F]
  | _ => simp_all only [specializeGraphParameter, chartExpression, map_mul, map_add, map_sub]

def fractionQuery23 (E : List (Formula K (Fin p ⊕ Fin c)))
    (A : Fin p → Formula K (Fin p ⊕ Fin c)) (B P U D : Formula K (Fin p ⊕ Fin c)) :
    Query K (Fin c) :=
  sectionTests19 E (fun _ : Fin 1 => .sub (.mul U (fractionSubst23 A B P).2)
      (.mul (fractionSubst23 A B P).1 D)) (fun i : Fin 0 => Fin.elim0 i)

theorem fractionQuery23_iff [IsDomain R] (z : Fin c → L) (E : List (Formula K (Fin p ⊕ Fin c)))
    (A : Fin p → Formula K (Fin p ⊕ Fin c)) (B P U D : Formula K (Fin p ⊕ Fin c))
    (x : Fin p → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter z)))
    (hφ : Function.Injective (algebraMap R F)) (y : Fin p → F)
    (hn : algebraMap R F (chartExpression x (specializeGraphParameter z B)) ≠ 0)
    (ha : ∀ i, y i * algebraMap R F (chartExpression x (specializeGraphParameter z B)) =
      algebraMap R F (chartExpression x (specializeGraphParameter z (A i)))) :
    Query.holds id (fractionQuery23 E A B P U D) (algebraMap L Ω ∘ z) ↔
      algebraMap R F (chartExpression x (specializeGraphParameter z U)) =
        chartExpression y (specializeGraphParameter z P) *
          algebraMap R F (chartExpression x (specializeGraphParameter z D)) := by
  simp only [fractionEvalMap23] at hn ha
  obtain ⟨nz, val⟩ := fractionSubst23_eval z (algebraMap R F ∘ x) y A B P hn ha
  rw [fractionQuery23, sectionTests19_iff z _ _ _ x full rel]
  simp only [specializeGraphParameter, chartExpression, sub_eq_zero,
    forall_const, IsEmpty.forall_iff, and_true]
  rw [← hφ.eq_iff, map_mul, map_mul]
  simp only [fractionEvalMap23]
  rw [← val, mul_right_comm (chartExpression y _), mul_left_inj' nz]
#print axioms fractionQuery23_iff
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
