import AtlasSection22Columns
import AtlasSection22Tangent
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
set_option maxHeartbeats 1800000
variable {K L Ω R F : Type} [Field K] [Field L] [Field Ω] [CommRing R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] [Field F] [Algebra R F] {p c r m : ℕ}

def columnProduct22 {I : Type} : (n : ℕ) → (Fin n → Formula K I) → Formula K I
  | 0, _ => .coeff 1
  | n+1, f => .mul (.mul (f 0) (f 0)) (columnProduct22 n fun i => f i.succ)

theorem columnProduct22_eval (z : Fin c → L) (x : Fin p → R) (n : ℕ)
    (f : Fin n → Formula K (Fin p ⊕ Fin c)) :
    chartExpression x (specializeGraphParameter z (columnProduct22 n f)) =
      ∏ i, (chartExpression x (specializeGraphParameter z (f i))) ^ 2 := by
  induction n with
  | zero => simp [columnProduct22, specializeGraphParameter, chartExpression]
  | succ n ih =>
    rw [columnProduct22, specializeGraphParameter, chartExpression, ih, Fin.prod_univ_succ]
    rw [specializeGraphParameter, chartExpression, pow_two]

def detQuery22 (E : List (Formula K (Fin p ⊕ Fin c)))
    (V : Fin m → Fin p → Formula K (Fin p ⊕ Fin c))
    (S N : Fin r → Fin m → Formula K (Fin p ⊕ Fin c))
    (T : Fin r → Formula K (Fin p ⊕ Fin c)) (D : Formula K (Fin p ⊕ Fin c)) :
    Query K (Fin c) :=
  sectionTests19 E (fun j => .sub (.mul (T j) (columnProduct22 m (N j)))
    (.mul (sectionDet22 fun k l => transitionNumerator22 (V k) (S j l) (N j l)) D))
    (fun i : Fin 0 => Fin.elim0 i)

theorem detQuery22_iff [IsDomain R] (z : Fin c → L) (E : List (Formula K (Fin p ⊕ Fin c)))
    (V : Fin m → Fin p → Formula K (Fin p ⊕ Fin c))
    (S N : Fin r → Fin m → Formula K (Fin p ⊕ Fin c))
    (T : Fin r → Formula K (Fin p ⊕ Fin c)) (D : Formula K (Fin p ⊕ Fin c))
    (x : Fin p → R) (full : Algebra.adjoin L (Set.range x) = ⊤)
    (rel : relations x (E.map (specializeGraphParameter z)))
    (hφ : Function.Injective (algebraMap R F))
    (hn : ∀ j l, algebraMap R F (chartExpression x (specializeGraphParameter z (N j l))) ≠ 0) :
    Query.holds id (detQuery22 E V S N T D) (algebraMap L Ω ∘ z) ↔
      let ev := fun q => algebraMap R F (chartExpression x (specializeGraphParameter (K:=K) z q))
      ∀ j, ev (T j) = (Matrix.of fun k l =>
        ev (transitionNumerator22 (V k) (S j l) (N j l)) / (ev (N j l)) ^ 2).det * ev D := by
  rw [detQuery22, sectionTests19_iff z _ _ _ x full rel]
  simp only [IsEmpty.forall_iff, and_true]
  apply forall_congr'
  intro j
  let A := fun k l => transitionNumerator22 (V k) (S j l) (N j l)
  let ev := fun q => chartExpression x (specializeGraphParameter (K:=K) z q)
  refine Iff.trans ?_ (sectionDet22_columns (Matrix.of fun k l => algebraMap R F (ev (A k l)))
    (fun l => algebraMap R F (ev (N j l))) (hn j)
    (algebraMap R F (ev (T j))) (algebraMap R F (ev D))).symm
  simp only [specializeGraphParameter, chartExpression, sub_eq_zero,
    columnProduct22_eval, sectionDet22_eval]
  rw [← hφ.eq_iff, map_mul, map_mul, map_prod, RingHom.map_det]
  simp only [map_pow]
  rfl
#print axioms detQuery22_iff
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
