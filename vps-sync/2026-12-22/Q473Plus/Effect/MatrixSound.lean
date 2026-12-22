import Q473Plus.Effect.MatrixWitness
namespace Q473Plus.Effect.Payload
open Atlas MvPolynomial
variable {K : Type} [Field K] {n d : ℕ}
theorem matrix_sound (E : List (Formula K (Fin n))) (p : Formula K (Fin n))
    (y : Fin n → Matrix (Fin d) (Fin d) K)
    (hc : ∀ i j, Commute (y i) (y j))
    (he : ∀ u ∈ E, matrixExpression y u = 0)
    (hp : matrixExpression y p ≠ 0) :
    p.poly id ∉ Ideal.span ((fun u : Formula K (Fin n) => u.poly id) '' {u | u ∈ E}) := by
  let A := Algebra.adjoin K (Set.range y)
  let _ : IsMulCommutative A := Algebra.isMulCommutative_adjoin K (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _; exact hc i j)
  let _ : CommRing A := { (inferInstance : Ring A) with
    mul_comm := fun a b => Subtype.ext (setLike_mul_comm a.property b.property) }
  let z : Fin n → A := fun i => ⟨y i, Algebra.subset_adjoin ⟨i,rfl⟩⟩
  let f := A.val.comp (aeval (R := K) z)
  have eq (u : Formula K (Fin n)) : matrixExpression y u = f (u.poly id) := by
    have hy : y = fun i => f (X i) := by
      funext i
      simp only [f,AlgHom.comp_apply,aeval_X]
      rfl
    exact (congrArg (fun w => matrixExpression w u) hy).trans (matrixExpression_map f u)
  have le : Ideal.span ((fun u : Formula K (Fin n) => u.poly id) '' {u | u ∈ E}) ≤
      RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    exact RingHom.mem_ker.mpr ((eq u).symm.trans (he u hu))
  intro m
  exact hp ((eq p).trans (RingHom.mem_ker.mp (le m)))

abbrev MatrixCode (K : Type) (n : ℕ) := Σ d : ℕ, Fin n → Fin d → Fin d → K

def matrixCheck [DecidableEq K] (E : List (Formula K (Fin n))) (p : Formula K (Fin n))
    (c : MatrixCode K n) : Bool :=
  let y := fun i => Matrix.of (c.2 i)
  decide ((∀ i j, y i * y j = y j * y i) ∧
    (∀ u ∈ E, matrixExpression y u = 0) ∧ matrixExpression y p ≠ 0)

theorem matrixCheck_iff [DecidableEq K] {F : Type} [Field F] [Algebra K F] (x : Fin n → F)
    (E : List (Formula K (Fin n))) (rel : relations x E) (p : Formula K (Fin n)) :
    (∃ c, matrixCheck E p c = true) ↔ chartExpression x p ≠ 0 := by
  constructor
  · rintro ⟨c,h⟩ hz
    simp only [matrixCheck,decide_eq_true_eq] at h
    apply matrix_sound E p (fun i => Matrix.of (c.2 i)) h.1 h.2.1 h.2.2
    rw [← rel,RingHom.mem_ker]
    exact (expression_aeval x p).trans hz
  · intro hp
    obtain ⟨d,y,hc,he,hn⟩ := matrix_witness x E rel p hp
    refine ⟨⟨d,fun i a b => y i a b⟩,?_⟩
    simp only [matrixCheck,decide_eq_true_eq]
    exact ⟨fun i j => (hc i j).eq,he,hn⟩
end Q473Plus.Effect.Payload
