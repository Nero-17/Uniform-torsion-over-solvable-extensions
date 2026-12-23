import SearchRootBatchCount
import SearchRootReverse

namespace Q473Plus.Effect.FiniteProof
open Degree SearchProgramRoot Extend19
noncomputable section

variable {K A : Type} [Field K] (L : List (MvPolynomial A K)) (d : ℕ) (a : Fin d → K)

def inverseRootPairs :=
  {z : (A × Fin d → K) × K //
    (∀ p ∈ rootEquations L d, MvPolynomial.eval (Sum.elim a z.1) p = 0) ∧
    MvPolynomial.eval (Sum.elim a z.1) (separableOpen K A d) * z.2 = 1}

theorem inverseRootSat (z : inverseRootPairs L d a) :
    satisfies (rootEquations L d) [separableOpen K A d] (Sum.elim a z.val.1) := by
  refine ⟨z.property.1, ?_⟩
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  intro h
  have e := z.property.2
  rw [h, zero_mul] at e
  exact zero_ne_one e

def inverseRootEquiv : coefficientFibre {p | p ∈ L} d a ≃ inverseRootPairs L d a where
  toFun u := by
    have h := (rootEquations_iff L d a u.val).mpr u.property
    exact ⟨(u.val, (MvPolynomial.eval (Sum.elim a u.val) (separableOpen K A d))⁻¹),
      h.1, mul_inv_cancel₀ (h.2 _ (by simp))⟩
  invFun z := ⟨z.val.1, (rootEquations_iff L d a z.val.1).mp (inverseRootSat L d a z)⟩
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hn := (inverseRootSat L d a z).2 (separableOpen K A d) (by simp)
      exact mul_left_cancel₀ hn ((mul_inv_cancel₀ hn).trans z.property.2.symm)

theorem inverseRootEquiv_fst (u : coefficientFibre {p | p ∈ L} d a) :
    (inverseRootEquiv L d a u).val.1 = u.val := rfl

variable {I α : Type} [CharZero K] [Encodable I]
    {J : I → Type} [∀ i, Finite (J i)]
    (E : ∀ i, List (MvPolynomial (J i) K)) (D : ℕ) (inner : α → ℕ → Prop)

theorem nativeRootInverseIff (n m : ℕ) :
    nativeRootOccurs E D inner (.inl n) m ↔
      ∃ x : I × Fin D, readRoot I D n = some x ∧
        ∃ a : Fin (x.2.val+1) → K,
          Nonempty (Fin m ↪ inverseRootPairs (E x.1) (x.2.val+1) a) := by
  classical
  constructor
  · rintro ⟨x,hx,a,s,rfl,hs⟩
    let f : ↥s → coefficientFibre {p | p ∈ E x.1} (x.2.val+1) a :=
      fun y => ⟨y.val, (rootEquations_iff _ _ a y.val).mp (hs _ y.property)⟩
    have inj : Function.Injective f := by
      intro u v e
      exact Subtype.ext (show (f u).val = (f v).val from congrArg Subtype.val e)
    let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥s = s.card by simp)).symm.toEmbedding
    exact ⟨x,hx,a,⟨(e.trans ⟨f,inj⟩).trans (inverseRootEquiv (E x.1) _ a).toEmbedding⟩⟩
  · rintro ⟨x,hx,a,⟨e⟩⟩
    let q := inverseRootEquiv (E x.1) (x.2.val+1) a
    let f : Fin m ↪ (J x.1 × Fin (x.2.val+1) → K) :=
      ⟨fun i => (q.symm (e i)).val, by
        intro i j h
        exact e.injective (q.symm.injective (Subtype.ext h))⟩
    refine ⟨x,hx,a,Finset.univ.map f,by simp,?_⟩
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact inverseRootSat (E x.1) _ a (e i)

#print axioms inverseRootEquiv
#print axioms inverseRootEquiv_fst
#print axioms nativeRootInverseIff
end
end Q473Plus.Effect.FiniteProof
