import TateNative98Choose
import TateNative98Normalize
namespace Q473Plus.Cad.Fiber7
theorem cadRestrictions98 {I C : Type} [Group C]
    {F Ω : I → Type} [∀ i, Field (F i)] [∀ i, Field (Ω i)]
    [∀ i, Algebra (F i) (Ω i)] [∀ i, IsGalois (F i) (Ω i)]
    (K : ∀ i, IntermediateField (F i) (Ω i)) [∀ i, FiniteDimensional (F i) (K i)]
    (ρ : ∀ i, (Ω i ≃ₐ[F i] Ω i) →* C) (T : Set (Subgroup C)) (ht : T.Finite)
    (rep : ∀ i, ∃ a : C, ((MulAut.conj a).toMonoidHom.comp (ρ i)).range ∈ T) (d : ℕ)
    (small : ∀ U ∈ T, {V : Subgroup U | V.FiniteIndex ∧ V.index ≤ d}.Finite)
    (degree : ∀ i, Module.finrank (F i) (K i) ≤ d) :
    ∃ a : I → C, (∀ i, ((MulAut.conj (a i)).toMonoidHom.comp (ρ i)).range ∈ T) ∧
      (Set.range (fun i => ((ρ i).comp (K i).fixingSubgroup.subtype).range.map
        (MulAut.conj (a i)).toMonoidHom)).Finite := by
  obtain ⟨a, ha, cad⟩ := chooseConjugators983 ρ T ht rep
  refine ⟨a,ha,normalizeFinite985 (fun i => ((ρ i).comp (K i).fixingSubgroup.subtype).range) a ?_⟩
  refine cadFields58 K ρ a d cad ?_ degree
  rintro _ ⟨i,rfl⟩
  exact small _ (ha i)
end Q473Plus.Cad.Fiber7
