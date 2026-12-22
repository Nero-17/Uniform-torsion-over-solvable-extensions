import SearchTableWords
namespace Q473Plus.Effect.FiniteProof
open Payload Atlas MvPolynomial
variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

theorem tableKernel (b : Module.Basis (Fin m) K L) (I : Ideal (MvPolynomial (Fin m) K))
    (one : 1 - tableLift b 1 ∈ I)
    (prod : ∀ i j, X i * X j - tableLift b (b i * b j) ∈ I) :
    RingHom.ker (aeval (R := K) b).toRingHom ≤ I := by
  let q := Ideal.Quotient.mkₐ K I
  have h1 : q 1 = q (tableLift b 1) := Ideal.Quotient.eq.mpr one
  have hm (i j : Fin m) : q (X i) * q (X j) = q (tableLift b (b i * b j)) := by
    rw [← map_mul]
    exact Ideal.Quotient.eq.mpr (prod i j)
  have mul (y : L) (j : Fin m) : q (tableLift b y) * q (X j) =
      q (tableLift b (y * b j)) := by
    rw [← b.sum_repr y,Finset.sum_mul,map_sum,map_sum,map_sum,map_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,map_smul,tableLift_basis,smul_mul_assoc,hm,smul_mul_assoc,map_smul,map_smul]
  have h (p : MvPolynomial (Fin m) K) : q p = q (tableLift b (aeval b p)) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C,show algebraMap K L a = a • (1 : L) by rw [Algebra.smul_def,mul_one],
        map_smul,map_smul,← h1,← map_smul,Algebra.smul_def,mul_one]
      rfl
    | add p r hp hr => rw [map_add,map_add,map_add,map_add,hp,hr]
    | mul_X p j hp => rw [map_mul,map_mul,aeval_X,hp,mul]
  intro p hp
  have hz : aeval b p = 0 := RingHom.mem_ker.mp hp
  have hq := h p
  rw [hz,map_zero,map_zero] at hq
  exact Ideal.Quotient.eq_zero_iff_mem.mp hq

set_option maxHeartbeats 1000000 in
theorem tableRelations (b : Module.Basis (Fin m) K L)
    (unit : Fin m → K) (prod : Fin m → Fin m → Fin m → K)
    (hu : ∀ i, unit i = b.repr 1 i)
    (hp : ∀ i j k, prod i j k = b.repr (b i * b j) k) :
    relations b (tableEquations unit prod) := by
  unfold relations
  apply le_antisymm
  · apply tableKernel b
    · apply Ideal.subset_span
      refine ⟨.sub (.coeff 1) (tableWord unit), (tableEquations_mem _ _ _).mpr (.inl rfl),?_⟩
      simp [Formula.poly,tableWord_spec b unit 1 hu]
    · intro i j
      apply Ideal.subset_span
      refine ⟨.sub (.mul (.var i) (.var j)) (tableWord (prod i j)),
        (tableEquations_mem _ _ _).mpr (.inr ⟨i,j,rfl⟩),?_⟩
      simp [Formula.poly,tableWord_spec b _ _ (hp i j)]
  · apply Ideal.span_le.mpr
    rintro _ ⟨p,hp',rfl⟩
    change aeval b (p.poly id) = 0
    rcases (tableEquations_mem unit prod p).mp hp' with rfl | ⟨i,j,rfl⟩
    · simp [Formula.poly,tableWord_spec b unit 1 hu,tableLift_eval]
    · simp [Formula.poly,tableWord_spec b _ _ (hp i j),tableLift_eval]
#print axioms tableRelations
end Q473Plus.Effect.FiniteProof
