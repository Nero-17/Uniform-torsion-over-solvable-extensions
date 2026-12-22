import Q473Plus.Effect.ZeroLocusProduct
import Q473Plus.Effect.MemberQuery
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R I Ω : Type} [Field Ω] {n : ℕ}

def chartZeros (one : R) (v : Fin n → I) : List (Formula R (Fin n)) → Test R I
  | [] => .zero (.sub (.coeff one) (.coeff one))
  | p :: ps => .conj (.zero (p.relabel v)) (chartZeros one v ps)

theorem chartZeros_spec (c : R → Ω) (one : R) (v : Fin n → I)
    (E : List (Formula R (Fin n))) (x : I → Ω) :
    (chartZeros one v E).holds c x ↔
    ∀ j : Fin E.length, eval (x ∘ v) ((E.get j).poly c) = 0 := by
  have aux : (chartZeros one v E).holds c x ↔
      ∀ q ∈ E, eval (x ∘ v) (q.poly c) = 0 := by
    induction E with
    | nil => simp [chartZeros,Test.holds,Formula.poly]
    | cons p ps ih =>
      simp only [chartZeros,Test.holds,Formula.eval_relabel,aeval_eq_eval,ih,List.forall_mem_cons]
  rw [aux]
  exact ⟨fun h j => h _ (List.get_mem _ _),fun h p hp => by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
    exact h j⟩

def chartVanish (one : R) (E : List (Formula R (Fin n))) (q : Formula R (Fin n ⊕ I)) :
    Query R I :=
  .all n (.imp (.atom (chartZeros one Sum.inl E)) (.atom (.zero q)))

theorem chartVanish_spec [IsAlgClosed Ω] (c : R → Ω) (one : R)
    (E : List (Formula R (Fin n))) (q : Formula R (Fin n ⊕ I)) (x : I → Ω)
    (rad : (Ideal.span (Set.range fun j : Fin E.length => (E.get j).poly c)).IsRadical)
    (p : MvPolynomial (Fin n) Ω)
    (rep : ∀ y, aeval (Sum.elim y x) (q.poly c) = eval y p) :
    holds c (chartVanish one E q) x ↔
      p ∈ Ideal.span (Set.range fun j : Fin E.length => (E.get j).poly c) := by
  rw [Degree.zeroLocusProduct_mem _ rad p]
  simp only [chartVanish,holds,chartZeros_spec,Test.holds,rep,Function.comp_def,Sum.elim_inl]

def productZeroQuery (one : R) (D : ℕ) (E : List (Formula R (Fin n))) : Query R Empty :=
  let N := (D+1)^n
  let p : Formula R (Fin n ⊕ (Fin N ⊕ (Fin N ⊕ Empty))) :=
    multiplier one D (fun i => .inr (.inl i)) Sum.inl
  let q : Formula R (Fin n ⊕ (Fin N ⊕ (Fin N ⊕ Empty))) :=
    multiplier one D (fun i => .inr (.inr (.inl i))) Sum.inl
  .both (.some n (.atom (chartZeros one Sum.inl E)))
    (.all N (.all N (.imp (chartVanish one E (.mul p q))
      (.imp (.imp (chartVanish one E p) (.atom (.zero (.coeff one)))) (chartVanish one E q)))))

theorem productZeroQuery_spec [IsAlgClosed Ω] (c : R → Ω) (one : R) (hc : c one = 1)
    (D : ℕ) (E : List (Formula R (Fin n)))
    (rad : (Ideal.span (Set.range fun j : Fin E.length => (E.get j).poly c)).IsRadical) :
    holds c (productZeroQuery one D E) (Empty.elim : Empty → Ω) ↔
      let J := Ideal.span (Set.range fun j : Fin E.length => (E.get j).poly c)
      J ≠ ⊤ ∧ ∀ u v : Fin ((D+1)^n) → Ω,
        coefficientPolynomial n D u * coefficientPolynomial n D v ∈ J →
        coefficientPolynomial n D u ∈ J ∨ coefficientPolynomial n D v ∈ J := by
  let N := (D+1)^n
  let p : Formula R (Fin n ⊕ (Fin N ⊕ (Fin N ⊕ Empty))) :=
    multiplier one D (fun i => .inr (.inl i)) Sum.inl
  let q : Formula R (Fin n ⊕ (Fin N ⊕ (Fin N ⊕ Empty))) :=
    multiplier one D (fun i => .inr (.inr (.inl i))) Sum.inl
  simp only [productZeroQuery,holds,chartZeros_spec,Function.comp_def,Sum.elim_inl,
    Degree.zeroLocusProduct_nonempty]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro v
  apply forall_congr'
  intro u
  let x := Sum.elim u (Sum.elim v (Empty.elim : Empty → Ω))
  have hp (y : Fin n → Ω) : aeval (Sum.elim y x) (p.poly c) =
      eval y (coefficientPolynomial n D u) := multiplier_eval c one hc _ _ _
  have hq (y : Fin n → Ω) : aeval (Sum.elim y x) (q.poly c) =
      eval y (coefficientPolynomial n D v) := multiplier_eval c one hc _ _ _
  have ht (y : Fin n → Ω) : aeval (Sum.elim y x) ((p.mul q).poly c) =
      eval y (coefficientPolynomial n D u * coefficientPolynomial n D v) := by
    rw [Formula.poly,map_mul,hp,hq,map_mul]
  rw [chartVanish_spec c one E _ x rad _ ht,chartVanish_spec c one E _ x rad _ hp,
    chartVanish_spec c one E _ x rad _ hq]
  simp only [Test.holds,Formula.poly,hc,map_one,one_ne_zero]
  rw [mul_comm (coefficientPolynomial n D v) (coefficientPolynomial n D u)]
  tauto
end Q473Plus.Effect.Atlas.Query
