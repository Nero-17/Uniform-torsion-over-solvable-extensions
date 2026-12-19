import Q473Plus.Effect.JacobianCode
import Q473Plus.Effect.DomainTest
namespace Q473Plus.Effect.Payload
open Atlas
variable {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R] {n : ℕ}

def ValidJacobianInput (E : List (Formula K (Fin n))) : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S), IsDomain S ∧ Algebra.Smooth K S ∧
    ∃ x : Fin n → S, Algebra.adjoin K (Set.range x) = ⊤ ∧ relations x E

theorem validJacobianInput [Algebra.Smooth K R] (x : Fin n → R)
    (full : Algebra.adjoin K (Set.range x) = ⊤) (E : List (Formula K (Fin n)))
    (rel : relations x E) : ValidJacobianInput E :=
  ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, x, full, rel⟩

variable [Encodable K] [DecidableEq K]

def erasedTest (E : List (Formula K (Fin n))) (ok : ValidJacobianInput E)
    (p : Formula K (Fin n)) : Bool := by
  let C := (Fin E.length → Formula K (Fin n)) ⊕ MatrixCode K n
  let decode := fun k => (Encodable.decode (α := C) k).getD (.inl fun _ => .coeff 0)
  have onto : Function.Surjective decode := fun q => ⟨Encodable.encode q,by
    simp only [decode,Encodable.encodek,Option.getD_some]⟩
  let check : C → Bool := Sum.elim (zeroCheck E p) (matrixCheck E p)
  have hit : ∃ c, check c = true := by
    classical
    obtain ⟨S,ring,alg,dom,_,x,_,rel⟩ := ok
    let f := IsScalarTower.toAlgHom K S (FractionRing S)
    have r := (map_relations f (IsFractionRing.injective S (FractionRing S)) x E).mpr rel
    by_cases h : chartExpression (f ∘ x) p = 0
    · have yes : ∃ c, zeroCheck E p c = true := by
        rw [zeroCheck_spec,← r,RingHom.mem_ker]
        exact (expression_aeval _ _).trans h
      obtain ⟨c,hc⟩ := yes
      exact ⟨.inl c,hc⟩
    · obtain ⟨c,hc⟩ := (matrixCheck_iff _ _ r p).mpr h
      exact ⟨.inr c,hc⟩
  exact (certificate decode onto check hit).val.isLeft

theorem erasedTest_eq (x : Fin n → R) (E : List (Formula K (Fin n))) (rel : relations x E)
    (ok : ValidJacobianInput E) : erasedTest E ok = (domainTest x E rel).val := by
  funext p
  rfl

theorem erasedTest_correct (E : List (Formula K (Fin n))) (ok : ValidJacobianInput E) :
    IdealTestCorrect E (erasedTest E ok) := by
  obtain ⟨S,ring,alg,dom,_,x,_,rel⟩ := ok
  exact (domainTest x E rel).property

def erasedJacobian (E : List (Formula K (Fin n))) (ok : ValidJacobianInput E) :
    Matrix (Fin n) (Fin n) (Formula K (Fin n)) := by
  let A := Matrix.of fun i (j : Fin E.length) => formulaPartial i (E.get j)
  let test := erasedTest E ok
  have hit : ∃ i, SymbolicJacobian.check A test i = true := by
    classical
    have correct := erasedTest_correct E ok
    obtain ⟨S,ring,alg,dom,smooth,x,full,rel⟩ := ok
    let B := Matrix.of fun i (j : Fin E.length) => chartPartial x i (E.get j)
    have ev : A.map (chartExpression x) = B := by
      have he (i : Fin n) (p : Formula K (Fin n)) :
          chartExpression x (formulaPartial i p) = chartPartial x i p := by
        induction p <;> simp_all [formulaPartial,chartExpression,chartPartial,apply_ite]
      ext i j
      exact he i (E.get j)
    have inv : ∃ X : Matrix (Fin E.length) (Fin n) S, B * X * B = B := by
      obtain ⟨P,hv,hr⟩ := formula_presentation x full E rel
      have h := jacobian_exact P
      simp_rw [hv,hr,← chartPartial_eq] at h
      obtain ⟨q,s,r,_⟩ := h
      exact matrix_inner_inverse B q s r
    exact (SymbolicJacobian.scan_eq x full B inv (SymbolicJacobian.check A test)
      (SymbolicJacobian.check_eq x E rel test correct A B ev)).imp fun _ h => h.1
  let index := (scan (SymbolicJacobian.check A test) hit 0 (Nat.zero_le _)).val
  let C := SymbolicJacobian.product A (SymbolicJacobian.candidate E.length n index)
  exact Matrix.of fun i j => .sub (.coeff (if i = j then 1 else 0)) (C i j)

theorem erasedJacobian_eq [DecidableEq R] [Algebra.Smooth K R] (x : Fin n → R)
    (full : Algebra.adjoin K (Set.range x) = ⊤) (E : List (Formula K (Fin n)))
    (rel : relations x E) (ok : ValidJacobianInput E) :
    erasedJacobian E ok =
      (jacobianCode x full E rel (domainTest x E rel).val (domainTest x E rel).property).val := by
  rfl

end Q473Plus.Effect.Payload
