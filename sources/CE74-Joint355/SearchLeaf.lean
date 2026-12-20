import SearchCode
import Q473Plus.Effect.LiftUnit
import Q473Plus.Effect.QueryEqual
import Q473Plus.Effect.TupleTransform
import Q473Plus.Effect.SetCheck

namespace Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p r : ℕ}

def rowNeg {I : Type} (one : R) (q : Query R I) : Query R I :=
  .imp q (.atom (.zero (.coeff one)))

theorem rowNeg_spec {I : Type} (c : R → k) (one : R) (ho : c one = 1)
    (q : Query R I) (x : I → Ω) : holds c (rowNeg one q) x ↔ ¬ holds c q x := by
  simp [rowNeg, holds, Test.holds, Formula.poly, ho]

def distinctRows (one : R) (n r : ℕ) {I : Type} : Query R ((Fin n × Fin r) ⊕ I) :=
  eachQuery one fun i : Fin n => eachQuery one fun j : Fin n =>
    if i = j then equal one (fun l : Fin r => Sum.inl (i,l)) (fun l => Sum.inl (i,l))
    else rowNeg one (equal one (fun l : Fin r => Sum.inl (i,l)) (fun l => Sum.inl (j,l)))

theorem distinctRows_spec (c : R → k) (one : R) (ho : c one = 1)
    {n : ℕ} {I : Type} (z : Fin n × Fin r → Ω) (x : I → Ω) :
    holds c (distinctRows one n r) (Sum.elim z x) ↔
      Function.Injective (fun i j => z (i,j)) := by
  simp only [distinctRows,eachQuery_spec]
  constructor
  · intro h i j e
    by_contra ne
    specialize h i j
    rw [if_neg ne,rowNeg_spec c one ho,holds_equal] at h
    exact h e
  · intro h i j
    split
    · exact (holds_equal _ _ _ _ _).mpr rfl
    · rename_i ne
      rw [rowNeg_spec c one ho,holds_equal]
      exact fun e => ne (h e)

def fibreLeaf (one : R) (q : Query R (Fin r ⊕ Fin p)) (d : ℕ) : Query R Empty :=
  .all p (allTuple (d+1) r (rowNeg one (.both
    (eachQuery one fun i : Fin (d+1) =>
      rename (Sum.elim (fun j => Sum.inl (i,j)) (fun j => Sum.inr (Sum.inl j))) q)
    (distinctRows one (d+1) r))))

theorem fibreLeaf_spec (c : R → k) (one : R) (ho : c one = 1)
    (q : Query R (Fin r ⊕ Fin p)) (d : ℕ) :
    holds c (fibreLeaf one q d) (Empty.elim : Empty → Ω) ↔
      ∀ x : Fin p → Ω, ∀ z : Fin (d+1) × Fin r → Ω,
        ¬ ((∀ i, holds c q (Sum.elim (fun j => z (i,j)) x)) ∧
          Function.Injective (fun i j => z (i,j))) := by
  rw [fibreLeaf,holds]
  apply forall_congr'
  intro x
  rw [allTuple_spec]
  apply forall_congr'
  intro z
  rw [rowNeg_spec c one ho,holds,eachQuery_spec,distinctRows_spec c one ho]
  apply not_congr
  apply and_congr_left'
  apply forall_congr'
  intro i
  rw [holds_rename]
  apply iff_of_eq
  apply congrArg (holds c q)
  funext y
  cases y <;> rfl

theorem fibreLeaf_sound (c : R → k) (one : R) (ho : c one = 1)
    (solve : Query R Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (q : Query R (Fin r ⊕ Fin p)) (d : ℕ) (ok : solve (fibreLeaf one q d) = true)
    {m : ℕ} (x : Fin p → Ω) (v : Fin m → Fin r → Ω)
    (inj : Function.Injective v) (mem : ∀ i, holds c q (Sum.elim (v i) x)) : m ≤ d := by
  by_contra! h
  let e := Fin.castLEEmb (show d+1 ≤ m from h)
  exact (fibreLeaf_spec c one ho q d).mp ((correct _).mp ok) x
    (fun ij => v (e ij.1) ij.2) ⟨fun i => mem (e i),inj.comp e.injective⟩

#print axioms fibreLeaf_sound
end Q473Plus.Effect.FiniteProof
