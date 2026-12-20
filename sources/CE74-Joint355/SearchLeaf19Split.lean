import SearchLeaf19Input
import Q473Plus.Effect.VectorSeparable

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Extend19 Degree Polynomial
variable {K Ω J : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] {d : ℕ}

theorem finite_split_table (E : List (MvPolynomial J K))
    (fin : Finite (points (MvPolynomial.map (algebraMap K Ω) '' {q | q ∈ E}) Ω))
    (a : Fin d → Ω) :
    Finite {x : J × Fin d → Ω //
      (∀ q ∈ rootEquations E d, MvPolynomial.aeval (Sum.elim a x) q = 0) ∧
      MvPolynomial.aeval (Sum.elim a x) (separableOpen K J d) ≠ 0} := by
  classical
  let S := {x : J × Fin d → Ω //
    (∀ q ∈ rootEquations E d, MvPolynomial.aeval (Sum.elim a x) q = 0) ∧
    MvPolynomial.aeval (Sum.elim a x) (separableOpen K J d) ≠ 0}
  let A := MvPolynomial.map (algebraMap K Ω) '' {q | q ∈ E}
  let p := fun (x : S) (j : J) => vectorPoly (fun i : Fin d => x.val (j,i))
  have code (x : S) : encodeFibre d (monicOfVector a) (p x) = Sum.elim a x.val := by
    funext u
    cases u with
    | inl i => exact monicOfVector_coeff a i
    | inr u => exact vectorPoly_coeff_fin (fun i => x.val (u.1,i)) u.2
  have hm := monicOfVector_monic a
  have hd := monicOfVector_degree a
  have deg (x : S) (j : J) : (p x j).degree < (monicOfVector a).degree := by
    rw [degree_eq_natDegree hm.ne_zero,hd]
    exact degree_sum_fin_lt _
  by_cases hs : (monicOfVector a).Separable
  · obtain ⟨equiv⟩ := split_fibre _ hm hs hd A
    let h : S → fibre (monicOfVector a) A := fun x => ⟨p x,deg x,by
      rintro _ ⟨q,hq,rfl⟩
      have hz : (MvPolynomial.aeval (p x) q) %ₘ monicOfVector a = 0 := by
        apply (Degree.fibre_equations _ hm hd (p x) (deg x) q).mp
        intro i
        rw [code]
        exact x.property.1 _ (List.mem_flatMap.mpr ⟨q,hq,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩)
      rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_map]
      rw [MvPolynomial.aeval_def] at hz
      simpa only [IsScalarTower.algebraMap_eq K Ω (Polynomial Ω)] using hz⟩
    haveI : Finite (points A Ω) := fin
    haveI : Finite (fibre (monicOfVector a) A) := Finite.of_injective equiv equiv.injective
    apply Finite.of_injective h
    intro x y eq
    have eqp : p x = p y := congrArg Subtype.val eq
    apply Subtype.ext
    funext ji
    have he := congrArg (fun v => encodeFibre d (monicOfVector a) v (.inr ji)) eqp
    simpa only [code,Sum.elim_inr] using he
  · haveI : IsEmpty S := ⟨fun x => hs (by
      apply (open_criterion (K := K) _ hm hd (p x)).mp
      rw [code]
      exact x.property.2)⟩
    exact inferInstanceAs (Finite S)

#print axioms finite_split_table
end Q473Plus.Effect.FiniteProof.Leaf19
