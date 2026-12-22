import Q473Plus.Effect.InverseKernel
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K S : Type} [Field K] [Field S] [Algebra K S] {n : ℕ}

def shiftFormula : Formula K (Fin n) → Formula K (Fin (n+1))
  | .coeff c => .coeff c
  | .var i => .var i.succ
  | .add a b => .add (shiftFormula a) (shiftFormula b)
  | .sub a b => .sub (shiftFormula a) (shiftFormula b)
  | .mul a b => .mul (shiftFormula a) (shiftFormula b)

def refineEquations (E : List (Formula K (Fin n))) (f : Formula K (Fin n)) :
    List (Formula K (Fin (n+1))) :=
  .sub (.mul (shiftFormula f) (.var 0)) (.coeff 1) :: E.map shiftFormula

theorem shift_poly (p : Formula K (Fin n)) :
    (shiftFormula p).poly id = rename Fin.succ (p.poly id) := by
  induction p <;> simp_all [shiftFormula,Formula.poly]

theorem refined_polys (E : List (Formula K (Fin n))) (f : Formula K (Fin n)) :
    Formula.poly id '' {p | p ∈ refineEquations E f} =
    insert (rename Fin.succ (f.poly id) * X 0 - 1)
      (rename Fin.succ '' (Formula.poly id '' {p | p ∈ E})) := by
  ext p
  simp only [refineEquations,Set.mem_image,Set.mem_ofPred_eq,List.mem_cons,List.mem_map,
    Set.mem_insert_iff]
  constructor
  · rintro ⟨_,rfl|⟨a,ha,rfl⟩,rfl⟩
    · left; simp [Formula.poly,shift_poly]
    · exact Or.inr ⟨_,⟨a,ha,rfl⟩,(shift_poly a).symm⟩
  · rintro (rfl|⟨_,⟨a,ha,rfl⟩,rfl⟩)
    · exact ⟨_,Or.inl rfl,by simp [Formula.poly,shift_poly]⟩
    · exact ⟨_,Or.inr ⟨a,ha,rfl⟩,shift_poly a⟩

theorem relations_field (A : Subalgebra K S) (y : Fin n → A)
    (E : List (Formula K (Fin n))) :
    relations y E ↔ relations (fun i => (y i : S)) E := by
  have h : A.val.comp (aeval (R := K) y) = aeval (fun i => (y i : S)) := by ext; simp
  unfold relations
  rw [← h]
  have eq : RingHom.ker (aeval (R := K) y).toRingHom =
      RingHom.ker (A.val.comp (aeval (R := K) y)).toRingHom := by
    ext p
    rw [RingHom.mem_ker,RingHom.mem_ker]
    exact (map_eq_zero_iff A.val (fun _ _ h => Subtype.ext h)).symm
  rw [eq]

theorem refine_relations (A B : Subalgebra K S) (x : Fin n → B) (y : Fin (n+1) → A)
    (tail : ∀ i, (y i.succ : S) = (x i : S)) (f : Formula K (Fin n))
    (unit : chartExpression (fun i => (x i : S)) f * (y 0 : S) = 1)
    (E : List (Formula K (Fin n))) (rel : relations x E) :
    relations y (refineEquations E f) := by
  rw [relations_field,relations,refined_polys]
  rw [relations_field] at rel
  rw [← expression_aeval] at unit
  exact inverse_kernel _ _ tail _ unit _ rel
end Q473Plus.Effect.Payload
