import SearchLeaf19Code
import SearchLeaf19Cut

namespace Q473Plus.Effect.FiniteProof.Leaf19
open Atlas Atlas.Query Extend19 Degree
variable {K Ω R I J : Type} [Field K] [Field Ω] [Algebra K Ω] {d r m : ℕ}

def rootQuery (zero one : R) (enc : ℕ → R) (e : I ≃ Fin r)
    (E : List (EquationCode (Fin d ⊕ I))) (g : EquationCode (Fin d ⊕ I)) :
    Query R (Fin r ⊕ Fin d) :=
  rename (Sum.elim Sum.inr (fun j => Sum.inl (e j))) (openChart zero one enc E g)

theorem rootQuery_spec (zero one : R) (enc : ℕ → R) (c : R → K)
    (hz : c zero = 0) (ho : c one = 1) (e : I ≃ Fin r)
    (E : List (EquationCode (Fin d ⊕ I))) (g : EquationCode (Fin d ⊕ I))
    (a : Fin d → Ω) (v : Fin r → Ω) :
    holds c (rootQuery zero one enc e E g) (Sum.elim v a) ↔
      (∀ p ∈ E.map (decodeEquation (c ∘ enc)), MvPolynomial.aeval (Sum.elim a (v ∘ e)) p = 0) ∧
      MvPolynomial.aeval (Sum.elim a (v ∘ e)) (decodeEquation (c ∘ enc) g) ≠ 0 := by
  rw [rootQuery,holds_rename]
  have h : Sum.elim v a ∘ (Sum.elim Sum.inr (fun j => Sum.inl (e j))) =
      Sum.elim a (v ∘ e) := by funext i; cases i <;> rfl
  rw [h]
  exact openChart_spec zero one enc c hz ho E g _

theorem sample_eval (z : I → K) (p : MvPolynomial I K) :
    MvPolynomial.aeval (algebraMap K Ω ∘ z) p =
      algebraMap K Ω (MvPolynomial.eval z p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,MvPolynomial.aeval_X,MvPolynomial.eval_X,Function.comp_apply,hp]

theorem cut_coords [Finite J] (zero one : R) (enc : ℕ → R) (c : R → K)
    (hz : c zero = 0) (ho : c one = 1) (e : J × Fin d ≃ Fin r)
    (E : List (EquationCode (Fin d ⊕ J × Fin d))) (g : EquationCode (Fin d ⊕ J × Fin d))
    (L : List (MvPolynomial J K))
    (he : E.map (decodeEquation (c ∘ enc)) = rootEquations L d)
    (hg : decodeEquation (c ∘ enc) g = separableOpen K J d)
    (occ : (cutRanked {p | p ∈ L} d).family.occurs m) :
    ∃ (a : Fin d → Ω) (v : Fin m → Fin r → Ω), Function.Injective v ∧
      ∀ i, holds c (rootQuery zero one enc e E g) (Sum.elim (v i) a) := by
  obtain ⟨a,s,rfl,hs⟩ := cutFibreOccurs L d m occ
  let u : Fin s.card ≃ ↥s :=
    (Fintype.equivFinOfCardEq (show Fintype.card ↥s = s.card by simp)).symm
  let v : Fin s.card → Fin r → Ω := fun i j => algebraMap K Ω ((u i).val (e.symm j))
  refine ⟨algebraMap K Ω ∘ a,v,?_,?_⟩
  · intro i k h
    apply u.injective
    apply Subtype.ext
    funext j
    apply (algebraMap K Ω).injective
    simpa only [v,Equiv.symm_apply_apply] using congrFun h (e j)
  · intro i
    have h : Sum.elim (algebraMap K Ω ∘ a) (v i ∘ e) =
        algebraMap K Ω ∘ Sum.elim a (u i).val := by
      funext j
      cases j <;> simp [v]
    rw [rootQuery_spec zero one enc c hz ho,he,hg,h]
    have hi := hs _ (u i).property
    constructor
    · intro p hp
      rw [sample_eval,hi.1 p hp,map_zero]
    · rw [sample_eval]
      intro heq
      exact hi.2 _ (by simp) ((algebraMap K Ω).injective (heq.trans (map_zero _).symm))

#print axioms cut_coords
end Q473Plus.Effect.FiniteProof.Leaf19
