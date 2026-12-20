import CommonTaggedFibre
import Q473Plus.Effect.CutPoint

namespace Q473Plus.Effect.Degree
variable {K J : Type} [Field K]

noncomputable def rootEquations (E : List (MvPolynomial J K)) (d : ℕ) :
    List (MvPolynomial (Fin d ⊕ J × Fin d) K) :=
  E.flatMap fun F => (List.finRange d).map fun i => (universalResidue d F).coeff i.val

theorem rootEquations_satisfies (E : List (MvPolynomial J K)) (d : ℕ)
    (a : Fin d → K) (x : J × Fin d → K)
    (hx : MvPolynomial.aeval (Sum.elim a x) (separableOpen K J d) ≠ 0 ∧
      ∀ F ∈ E, ∀ i : Fin d,
        MvPolynomial.aeval (Sum.elim a x) ((universalResidue d F).coeff i.val) = 0) :
    Q473Plus.Effect.FiniteProof.Extend19.satisfies
      (rootEquations E d) [separableOpen K J d] (Sum.elim a x) := by
  have compat (p : MvPolynomial (Fin d ⊕ J × Fin d) K) :
      MvPolynomial.eval (Sum.elim a x) p = MvPolynomial.aeval (Sum.elim a x) p := by
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.eval_X, MvPolynomial.aeval_X]
  constructor
  · intro p hp
    unfold rootEquations at hp
    obtain ⟨F,hF,hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp'
    rw [compat]
    exact hx.2 F hF i
  · intro p hp
    obtain rfl := List.mem_singleton.mp hp
    rw [compat]
    exact hx.1

end Q473Plus.Effect.Degree
