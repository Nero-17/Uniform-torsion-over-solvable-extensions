import TateNative48CAD
import Mathlib.FieldTheory.Galois.Infinite
namespace Q473Plus.Cad.Fiber7

theorem coverByDegree58 {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    (K : IntermediateField F Ω) [FiniteDimensional F K] (d : ℕ)
    (hd : Module.finrank F K ≤ d) :
    ∃ t : Fin d → (Ω ≃ₐ[F] Ω), ∀ g, ∃ j x, g = t j * K.fixingSubgroup.subtype x := by
  classical
  have eq : Module.finrank F K = K.fixingSubgroup.index := by
    rw [IntermediateField.finrank_eq_fixingSubgroup_index Ω]
  let H := K.fixingSubgroup
  have pos : Nat.card ((Ω ≃ₐ[F] Ω) ⧸ H) ≠ 0 := by
    change K.fixingSubgroup.index ≠ 0
    rw [← eq]
    exact Module.finrank_pos.ne'
  letI := Nat.finite_of_card_ne_zero pos
  letI := Fintype.ofFinite ((Ω ≃ₐ[F] Ω) ⧸ H)
  have small : Fintype.card ((Ω ≃ₐ[F] Ω) ⧸ H) ≤ d := by
    rw [← Nat.card_eq_fintype_card]
    exact eq.ge.trans hd
  let code := (Fintype.equivFin ((Ω ≃ₐ[F] Ω) ⧸ H)).toEmbedding.trans (Fin.castLEEmb small)
  have pick : ∀ i : Fin d, ∃ a : Ω ≃ₐ[F] Ω,
      ∀ g : Ω ≃ₐ[F] Ω, code (QuotientGroup.mk g) = i → a⁻¹ * g ∈ H := by
    intro i
    by_cases hi : ∃ g : Ω ≃ₐ[F] Ω, code (QuotientGroup.mk g) = i
    · obtain ⟨a, ha⟩ := hi
      exact ⟨a, fun g hg => QuotientGroup.eq.mp (code.injective (ha.trans hg.symm))⟩
    · exact ⟨1, fun g hg => (hi ⟨g, hg⟩).elim⟩
  choose t ht using pick
  refine ⟨t, ?_⟩
  intro g
  let j := code (QuotientGroup.mk g)
  exact ⟨j, ⟨(t j)⁻¹ * g, ht j g rfl⟩, (mul_inv_cancel_left (t j) g).symm⟩

theorem cadFields58 {I C : Type} [Group C]
    {F Ω : I → Type} [∀ i, Field (F i)] [∀ i, Field (Ω i)]
    [∀ i, Algebra (F i) (Ω i)] [∀ i, IsGalois (F i) (Ω i)]
    (K : ∀ i, IntermediateField (F i) (Ω i)) [∀ i, FiniteDimensional (F i) (K i)]
    (ρ : ∀ i, (Ω i ≃ₐ[F i] Ω i) →* C) (a : I → C) (d : ℕ)
    (cad : (Set.range (fun i => ((MulAut.conj (a i)).toMonoidHom.comp (ρ i)).range)).Finite)
    (small : ∀ U ∈ Set.range (fun i => ((MulAut.conj (a i)).toMonoidHom.comp (ρ i)).range),
      {V : Subgroup U | V.FiniteIndex ∧ V.index ≤ d}.Finite)
    (degree : ∀ i, Module.finrank (F i) (K i) ≤ d) :
    ∃ S : Set (Subgroup C), S.Finite ∧ ∀ i, ∃ H ∈ S,
      ((ρ i).comp (K i).fixingSubgroup.subtype).range =
        H.map (MulAut.conj ((a i)⁻¹)).toMonoidHom :=
  finiteConjugateRestrictions48 ρ (fun i => (K i).fixingSubgroup.subtype) a d cad small
    (fun i => coverByDegree58 (K i) d (degree i))

end Q473Plus.Cad.Fiber7
