import SearchRootEquations
namespace Q473Plus.Effect.Degree
open Q473Plus.Effect.FiniteProof
variable {K J : Type} [Field K]

theorem rootEquations_iff (E : List (MvPolynomial J K)) (d : ℕ)
    (a : Fin d → K) (x : J × Fin d → K) :
    Extend19.satisfies (rootEquations E d) [separableOpen K J d] (Sum.elim a x) ↔
      MvPolynomial.aeval (Sum.elim a x) (separableOpen K J d) ≠ 0 ∧
      ∀ F ∈ E, ∀ i : Fin d,
        MvPolynomial.aeval (Sum.elim a x) ((universalResidue d F).coeff i.val) = 0 := by
  refine ⟨?_, rootEquations_satisfies E d a x⟩
  intro h
  have compat (p : MvPolynomial (Fin d ⊕ J × Fin d) K) :
      MvPolynomial.eval (Sum.elim a x) p = MvPolynomial.aeval (Sum.elim a x) p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.eval_X, MvPolynomial.aeval_X]
  constructor
  · rw [← compat]
    exact h.2 _ (by simp)
  · intro F hF i
    rw [← compat]
    apply h.1
    exact List.mem_flatMap.mpr ⟨F,hF,List.mem_map.mpr ⟨i,by simp,rfl⟩⟩

theorem rootFibre_reverse (E : List (MvPolynomial J K)) (d m : ℕ)
    (h : Extend19.fibreOccurs (fun _ : Unit => K) (fun _ => rootEquations E d)
      (fun _ => [separableOpen K J d]) () m) :
    (coefficientFamily {p | p ∈ E} d).occurs m := by
  classical
  obtain ⟨a,s,rfl,hs⟩ := h
  let f : ↥s → coefficientFibre {p | p ∈ E} d a :=
    fun x => ⟨x.val,(rootEquations_iff E d a x.val).mp (hs _ x.property)⟩
  have inj : Function.Injective f := by
    intro x y e
    have hv : (f x).val = (f y).val := congrArg Subtype.val e
    exact Subtype.ext hv
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥s = s.card by simp)).symm.toEmbedding
  exact ⟨coefficientBase a,coefficientBase_valid _ a,
    ⟨(e.trans ⟨f,inj⟩).trans (coefficientFamilyEmbedding _ a)⟩⟩

#print axioms rootFibre_reverse
end Q473Plus.Effect.Degree
