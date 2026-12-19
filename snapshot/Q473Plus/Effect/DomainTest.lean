import Q473Plus.Effect.RelationDecision
import Q473Plus.Effect.AffineRelations
namespace Q473Plus.Effect.Payload
open Atlas
variable {K R : Type} [Field K] [CommRing R] [IsDomain R] [Algebra K R]
  {n : ℕ} [Encodable K] [DecidableEq K]

def domainTest (x : Fin n → R) (E : List (Formula K (Fin n))) (rel : relations x E) :
    {test : Formula K (Fin n) → Bool // IdealTestCorrect E test} := by
  let f := IsScalarTower.toAlgHom K R (FractionRing R)
  have r := (map_relations f (IsFractionRing.injective R (FractionRing R)) x E).mpr rel
  have split (p : Formula K (Fin n)) : (∃ c, matrixCheck E p c = true) ↔
      ¬ ∃ c, zeroCheck E p c = true := by
    rw [matrixCheck_iff _ _ r,zeroCheck_spec,← r,RingHom.mem_ker]
    change chartExpression (f ∘ x) p ≠ 0 ↔ ¬ MvPolynomial.aeval (f ∘ x) (p.poly id) = 0
    rw [expression_aeval]
  let C := (Fin E.length → Formula K (Fin n)) ⊕ MatrixCode K n
  let solve (p : Formula K (Fin n)) : {c : C // Sum.elim (zeroCheck E p) (matrixCheck E p) c = true} := by
    let decode := fun k => (Encodable.decode (α := C) k).getD (.inl fun _ => .coeff 0)
    have onto : Function.Surjective decode := fun q => ⟨Encodable.encode q,by
      simp only [decode,Encodable.encodek,Option.getD_some]⟩
    let check : C → Bool := Sum.elim (zeroCheck E p) (matrixCheck E p)
    have hit : ∃ c, check c = true := by
      classical
      by_cases h : ∃ c, zeroCheck E p c = true
      · obtain ⟨c,hc⟩ := h
        exact ⟨.inl c,hc⟩
      · obtain ⟨c,hc⟩ := (split p).mpr h
        exact ⟨.inr c,hc⟩
    exact certificate decode onto check hit
  refine ⟨fun p => (solve p).val.isLeft,fun p => ?_⟩
  rw [← zeroCheck_spec]
  change (solve p).val.isLeft = true ↔ _
  generalize solve p = s
  obtain ⟨c,hc⟩ := s
  cases c with
  | inl c => exact iff_of_true rfl ⟨c,hc⟩
  | inr c => exact iff_of_false Bool.false_ne_true ((split p).mp ⟨c,hc⟩)
end Q473Plus.Effect.Payload
