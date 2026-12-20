import AtlasSectionRowFormula19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K L R : Type} [Field K] [Field L] [CommRing R]
    [Algebra K L] [Algebra L R] {p c m : ℕ}

def sectionDetAux22 {I : Type} : (n : ℕ) → (Fin n → Fin n → Formula K I) → Formula K I
  | 0, _ => .coeff 1
  | n+1, A => rowSum19 (n+1) fun j =>
      .mul (.mul (.coeff ((-1 : K) ^ j.val)) (A 0 j))
        (sectionDetAux22 n fun i k => A i.succ (j.succAbove k))

def sectionDet22 (A : Fin m → Fin m → Formula K (Fin p ⊕ Fin c)) :
    Formula K (Fin p ⊕ Fin c) := sectionDetAux22 m A

theorem sectionDet22_eval (y : Fin c → L) (x : Fin p → R)
    (A : Fin m → Fin m → Formula K (Fin p ⊕ Fin c)) :
    chartExpression x (specializeGraphParameter y (sectionDet22 A)) =
      (Matrix.of fun i j => chartExpression x (specializeGraphParameter y (A i j))).det := by
  unfold sectionDet22
  induction m with
  | zero => simp [sectionDetAux22, specializeGraphParameter, chartExpression]
  | succ n ih =>
    rw [sectionDetAux22, rowSum19_eval, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro j _
    simp only [specializeGraphParameter, chartExpression, map_pow, map_neg, map_one, ih,
      Matrix.of_apply]
    <;> rfl
#print axioms sectionDet22_eval
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
