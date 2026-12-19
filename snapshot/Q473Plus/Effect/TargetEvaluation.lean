import Q473Plus.Effect.TargetLift
import Q473Plus.Effect.IndexedWords
namespace Q473Plus.Effect
variable {K S J : Type} [Field K] [Field S] [Algebra K S]
    (A : J → Subalgebra K S) (h t : J → Sˣ) {a b c l : ℕ}

theorem target_evaluation [DecidableEq K] (H : Fin l → S × (∀ j, A j))
    (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (s T : S × (∀ j, A j)) (hs : s ∈ tupleSpace A h t (-1,a))
    (ht : T ∈ tupleSpace A h t (b,-1)) (i q : Fin l)
    (U : (Fin a → Fin (b+c) → Fin l) → K)
    (eq : ∑ w, U w • (∏ k, ∏ u, (H (w k u)).1) = s.1 * ((H i).1 * (T.1 * (H q).1^c)^a))
    (ev : (S × (∀ j, A j)) →ₐ[K] K) :
    (indexedArray U).eval (fun w => ∏ u, ev (H (w u))) =
      ev s * (ev (H i) * (ev T * ev (H q)^c)^a) := by
  rw [indexedArray_eq,wordForm_value]
  have e := congrArg ev (target_lift A h t H hh s T hs ht i q U eq)
  simp only [map_sum,map_smul,smul_eq_mul,map_prod,map_mul,map_pow] at e
  exact e

theorem twist_nonzero {Ω : Type} [Field Ω] [Algebra K Ω]
    (H : Fin l → S × (∀ j, A j))
    (T : J → S × (∀ j, A j)) (units : ∀ j, IsUnit ((T j).2 j))
    (j : J) (v : A j →ₐ[K] Ω)
    (hh : ∃ q, tupleEval A j v (H q) ≠ 0) (c : ℕ) :
    (fun p : J × Fin l => tupleEval A j v (T p.1) * tupleEval A j v (H p.2)^c) ≠ 0 := by
  obtain ⟨q,hq⟩ := hh
  intro bad
  exact mul_ne_zero ((units j).map v).ne_zero (pow_ne_zero c hq) (congrFun bad (j,q))
end Q473Plus.Effect
