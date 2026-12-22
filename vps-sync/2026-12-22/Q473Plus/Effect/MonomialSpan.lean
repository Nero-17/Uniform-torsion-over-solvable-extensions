import Q473Plus.Effect.VerifiedCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Polynomial
open scoped Pointwise
variable {K : Type} [Field K] {n : ℕ}

theorem monomial_span (I : Ideal (MvPolynomial (Fin n) K))
    (p : Fin n → K[X]) (monic : ∀ i, (p i).Monic)
    (root : ∀ i, aeval (Ideal.Quotient.mkₐ K I (MvPolynomial.X i)) (p i) = 0) :
    ∃ S : Finset (MvPolynomial (Fin n) K ⧸ I),
      Submodule.span K (S : Set (MvPolynomial (Fin n) K ⧸ I)) = ⊤ ∧
      S.card ≤ ∏ i, (p i).natDegree := by
  classical
  let q := Ideal.Quotient.mkₐ K I
  let x := fun i => q (MvPolynomial.X i)
  let powers := fun i => Set.range (fun j : Fin (p i).natDegree => x i ^ j.val)
  let box := fun e : (i : Fin n) → Fin (p i).natDegree => ∏ i, x i ^ (e i).val
  refine ⟨Finset.univ.image box, ?_, Finset.card_image_le.trans ?_⟩
  · have inc : (∏ i, powers i) ⊆ (↑(Finset.univ.image box) : Set _) := by
      intro a ha
      obtain ⟨g,hg,rfl⟩ := (Set.mem_finsetProd _ _ _).mp ha
      have h : ∀ i, ∃ j : Fin (p i).natDegree, x i ^ j.val = g i :=
        fun i => hg (Finset.mem_univ i)
      choose e he using h
      exact Finset.mem_image.mpr ⟨e,Finset.mem_univ _,Finset.prod_congr rfl (fun i _ => he i)⟩
    apply top_unique
    refine le_trans ?_ (Submodule.span_mono inc)
    rw [← Submodule.prod_span]
    intro a ha; clear ha
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I a
    induction f using MvPolynomial.induction_on' with
    | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
    | monomial u c =>
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _),
        map_mul, map_prod]
      change algebraMap K _ c * (∏ i, q (MvPolynomial.X i ^ u i)) ∈ _
      rw [← Algebra.smul_def]
      apply Submodule.smul_mem
      suffices ∀ s : Finset (Fin n), (∏ i ∈ s, q (MvPolynomial.X i ^ u i)) ∈
          ∏ i ∈ s, Submodule.span K (powers i) from this _
      intro s
      induction s using Finset.induction_on with
      | empty => simp; exact ⟨1,map_one _⟩
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        refine Submodule.mul_mem_mul ?_ ih
        rw [map_pow]
        apply (PowerBasis.mem_span_pow' (R := K) (x := x i) (d := (p i).natDegree)).mpr
        refine ⟨((Polynomial.X : K[X]) ^ u i) %ₘ p i, (degree_modByMonic_lt _ (monic i)).trans_le degree_le_natDegree, ?_⟩
        have hr : aeval (x i) (p i) = 0 := root i
        have h := congrArg (aeval (x i)) (modByMonic_add_div (Polynomial.X ^ u i) (p i))
        simpa [hr] using h.symm
  · simp [Fintype.card_pi]
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
