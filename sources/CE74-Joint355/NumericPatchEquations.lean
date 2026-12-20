import NumericPatch
import Q473Plus.Effect.DivisorEquation
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily Atlas PrimeSpectrum

theorem numericPatchEquations {K I : Type} [Field K] {n m l : I → ℕ}
    (g : ∀ i, Fin (m i) → Formula K (Fin (n i)))
    (f : ∀ i, Fin (l i) → Formula K (Fin (n i)))
    {T : Scheme.{0}} {U : I → Scheme.{0}}
    (j : ∀ i, U i ⟶ T)
    (a : ∀ i, U i → PrimeSpectrum (MvPolynomial (Fin (n i)) K))
    (good : Set T)
    (chart : ∀ i, numericZeros g i = Set.range (a i))
    (basis : ∀ i x, j i x ∈ good ↔ ∃ k, (f i k).poly id ∉ (a i x).asIdeal)
    (i : I) :
    numericZeros (m := fun b => m b + l b) (fun b => Fin.append (g b) (f b)) i =
      a i '' (j i ⁻¹' goodᶜ) := by
  ext p
  change Atlas.Query.equations id (Fin.append (g i) (f i)) ≤ p.asIdeal ↔ _
  rw [Atlas.Query.equations_append,sup_le_iff]
  change p ∈ numericZeros g i ∧ Atlas.Query.equations id (f i) ≤ p.asIdeal ↔ _
  rw [chart]
  constructor
  · rintro ⟨⟨x,rfl⟩,h⟩
    refine ⟨x,?_,rfl⟩
    change j i x ∉ good
    intro hx
    obtain ⟨k,hk⟩ := (basis i x).mp hx
    exact hk (h (Ideal.subset_span ⟨k,rfl⟩))
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨x,rfl⟩,Ideal.span_le.mpr ?_⟩
    rintro _ ⟨k,rfl⟩
    by_contra hk
    exact hx ((basis i x).mpr ⟨k,hk⟩)
end Q473Plus.Effect.Payload
