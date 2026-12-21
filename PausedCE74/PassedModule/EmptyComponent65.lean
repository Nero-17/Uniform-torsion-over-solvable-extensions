import AtlasStrat23SupportDrop
namespace Q473Plus.Effect.FiniteProof.Strat23Support
open Payload AlgebraicGeometry MvPolynomial
set_option backward.isDefEq.respectTransparency false
private theorem emptyCard72 (X : Type*) [IsEmpty X] : Nat.card X = 0 := by
  letI : Fintype X := Fintype.ofIsEmpty
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_eq_zero

theorem emptyOfNoComponents65 {X : Type*} [TopologicalSpace X]
    (h : irreducibleComponents X = ∅) : IsEmpty X := by
  constructor
  intro x
  have hx := irreducibleComponent_mem_irreducibleComponents x
  rw [h] at hx
  exact hx

theorem emptyEffectiveFibre65 {X B : Type*} [TopologicalSpace X]
    (p : X → B) (total : Set X) (b : B)
    (h : irreducibleComponents ↥(Subtype.val ⁻¹' total : Set ↥(p ⁻¹' {b})) = ∅) :
    Nat.card ↥(Subtype.val ⁻¹' total : Set ↥(p ⁻¹' {b})) = 0 ∧ b ∉ p '' total := by
  letI := emptyOfNoComponents65 h
  refine ⟨(emptyCard72 _), ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact (emptyOfNoComponents65 h).false ⟨⟨x, rfl⟩, hx⟩

theorem emptyClosedRemainder65 {K B T : Type} [Field K]
    (E : List (MvPolynomial (B ⊕ T) K)) (g q a : MvPolynomial (B ⊕ T) K)
    (h : irreducibleComponents ↥(chartFamily (a :: E) (q * g)).total = ∅) :
    let H := chartFamily (a :: E) (q * g)
    H.total = ∅ ∧ ∀ b : H.B,
      Nat.card ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {b})) = 0 ∧ b ∉ H.π '' H.total := by
  intro H
  have he : IsEmpty ↥H.total := emptyOfNoComponents65 h
  constructor
  · exact Set.eq_empty_iff_forall_notMem.mpr fun x hx => he.false ⟨x, hx⟩
  intro b
  letI : IsEmpty ↥(Subtype.val ⁻¹' H.total : Set ↥(H.π ⁻¹' {b})) :=
    ⟨fun w => he.false ⟨w.val.val, w.property⟩⟩
  refine ⟨(emptyCard72 _), ?_⟩
  rintro ⟨x, hx, _⟩
  exact he.false ⟨x, hx⟩
#print axioms emptyEffectiveFibre65
#print axioms emptyClosedRemainder65
end Q473Plus.Effect.FiniteProof.Strat23Support


