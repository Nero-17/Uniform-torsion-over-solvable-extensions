import AtlasSectionGradient19
import AtlasSectionSpanRows19
import AtlasSectionTestList19
import AtlasSectionDerivativeDual19
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential MvPolynomial
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K L Ω R : Type} [Field K] [Field L] [Field Ω] [CommRing R]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    [Algebra L R] [IsAlgClosed Ω] {b c m : ℕ}

def rowSum19 {I : Type} : (n : ℕ) → (Fin n → Formula K I) → Formula K I
  | 0, _ => .coeff 0
  | n+1, f => .add (f 0) (rowSum19 n fun i => f i.succ)

theorem rowSum19_eval (y : Fin c → L) (x : Fin b → R) (n : ℕ)
    (f : Fin n → Formula K (Fin b ⊕ Fin c)) :
    chartExpression x (specializeGraphParameter y (rowSum19 n f)) =
      ∑ i, chartExpression x (specializeGraphParameter y (f i)) := by
  induction n with
  | zero => simp [rowSum19,specializeGraphParameter,chartExpression]
  | succ n ih =>
    rw [rowSum19,specializeGraphParameter,chartExpression,ih,Fin.sum_univ_succ]

def kronecker19 (i j : Fin b) : Formula K (Fin b ⊕ Fin c) :=
  .coeff (if i=j then 1 else 0)

theorem kronecker19_eval (y : Fin c → L) (x : Fin b → R) (i j : Fin b) :
    chartExpression x (specializeGraphParameter y (kronecker19 (K:=K) i j)) =
    if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [h,kronecker19,specializeGraphParameter,chartExpression]

def spanTest19 (E : List (Formula K (Fin b ⊕ Fin c))) (f : Fin m → Fin b)
    (B : Fin b → Fin E.length → Formula K (Fin b ⊕ Fin c))
    (W : Fin b → Fin m → Formula K (Fin b ⊕ Fin c)) : Query K (Fin c) :=
  overlapConj 1 fun i : Fin b => sectionTests19 E
    (fun j : Fin b => .sub (.add
      (rowSum19 E.length (fun t => .mul (B i t) (partial19 j (E.get t))))
      (rowSum19 m (fun k => .mul (W i k) (kronecker19 j (f k))))) (kronecker19 j i))
    (fun j : Fin 0 => Fin.elim0 j)
#print axioms rowSum19_eval
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
