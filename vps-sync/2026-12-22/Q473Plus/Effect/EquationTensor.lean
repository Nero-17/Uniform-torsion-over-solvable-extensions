import Q473Plus.Effect.FibreEquations
import Q473Plus.Effect.FibreTensor

namespace Q473Plus.Effect.Degree
open UniformBombieriLang.BirationalTypes Polynomial
variable {k K J : Type} [Field k] [Field K] [Algebra k K] {e : ℕ}

theorem vectorPoly_coeff_fin (x : Fin e → K) (i : Fin e) :
    (vectorPoly x).coeff i.val = x i := by
  simp only [vectorPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    exact if_neg (fun eq => h (Fin.ext eq.symm))
  · simp

theorem equation_coordinates (f : Polynomial k) (hm : f.Monic) (hd : f.natDegree = e)
    (E : Set (MvPolynomial J k)) (z : J × Fin e → K)
    (equations : ∀ F ∈ E, ∀ i : Fin e,
      MvPolynomial.aeval (Sum.elim (fun i : Fin e => algebraMap k K (f.coeff i.val)) z)
        ((universalResidue e F).coeff i.val) = 0) :
    ∃ p : algebraFibre f E K, (fun a : J × Fin e => (p.val a.1).coeff a.2.val) = z := by
  let p := fun j : J => vectorPoly (fun i : Fin e => z (j,i))
  have deg (j : J) : (p j).degree < f.degree := by
    rw [degree_eq_natDegree hm.ne_zero, hd]
    exact degree_sum_fin_lt (fun i : Fin e => z (j,i))
  have code : encodeFibre e (f.map (algebraMap k K)) p =
      Sum.elim (fun i : Fin e => algebraMap k K (f.coeff i.val)) z := by
    funext a
    cases a with
    | inl i => simp [encodeFibre, coeff_map]
    | inr a => exact vectorPoly_coeff_fin (fun i => z (a.1,i)) a.2
  have sol (F : MvPolynomial J k) (hF : F ∈ E) :
      (MvPolynomial.aeval p F) %ₘ f.map (algebraMap k K) = 0 := by
    apply (fibre_equations (f.map (algebraMap k K)) (hm.map _)
      ((hm.natDegree_map _).trans hd) p (fun j => by rw [hm.degree_map]; exact deg j) F).mp
    rw [code]
    exact equations F hF
  refine ⟨⟨p,deg,sol⟩,?_⟩
  funext a
  exact vectorPoly_coeff_fin (fun i => z (a.1,i)) a.2

theorem equation_tensor [CharZero k] [IsAlgClosed k]
    (f : Polynomial k) (hm : f.Monic) (hs : f.Separable)
    (hd : f.natDegree = e) (E : Set (MvPolynomial J k))
    (gt : ∀ y : algebraPoints E K, GeneralType k (IntermediateField.adjoin k (Set.range y.val)))
    (z : J × Fin e → K)
    (equations : ∀ F ∈ E, ∀ i : Fin e,
      MvPolynomial.aeval (Sum.elim (fun i : Fin e => algebraMap k K (f.coeff i.val)) z)
        ((universalResidue e F).coeff i.val) = 0) :
    bigTensorSystem k (IntermediateField.adjoin k (Set.range z)) e := by
  obtain ⟨p,hp⟩ := equation_coordinates f hm hd E z equations
  rw [← hp]
  exact fibre_tensor f hm hs hd E gt p

end Q473Plus.Effect.Degree

