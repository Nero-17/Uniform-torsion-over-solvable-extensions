import NumericAtlas
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry GeometricFamily Atlas PrimeSpectrum

variable {K I : Type} [Field K] [NumberField K] [DecidableEq K] [Fintype I]
  {n m : I → ℕ} (g : ∀ i, Fin (m i) → Formula K (Fin (n i)))
  {T : Scheme.{0}} {U : I → Scheme.{0}}
  (j : ∀ i, U i ⟶ T) [∀ i, IsOpenImmersion (j i)]
  (a : ∀ i, U i → PrimeSpectrum (MvPolynomial (Fin (n i)) K))

noncomputable def numericZeros (i : I) :=
  zeroLocus (Ideal.span (Set.range fun l => (g i l).poly id) :
    Set (MvPolynomial (Fin (n i)) K))

theorem numericPatch (Z : Set T) (inj : ∀ i, Function.Injective (a i))
    (cover : ∀ z : T, ∃ i x, j i x = z)
    (charts : ∀ i, numericZeros g i = a i '' (j i ⁻¹' Z)) :
    NumericAtlas g Z := by
  classical
  have hx (i : I) (p : ↥(numericZeros g i)) :
      ∃ x : U i, j i x ∈ Z ∧ a i x = p.val := by
    exact (Set.ext_iff.mp (charts i) p.val).mp p.property
  choose x hit coord using hx
  let e : ∀ i, ↥(numericZeros g i) ↪ Z := fun i =>
    ⟨fun p => ⟨_,hit i p⟩, by
      intro p q h
      have he : j i (x i p) = j i (x i q) := congrArg Subtype.val h
      apply Subtype.ext
      exact (coord i p).symm.trans
        ((congrArg (a i) ((j i).isOpenEmbedding.injective he)).trans (coord i q))⟩
  refine ⟨e,?_⟩
  intro z
  obtain ⟨i,y,hy⟩ := cover z.val
  have mem : a i y ∈ numericZeros g i := by
    rw [charts]
    exact ⟨y,show j i y ∈ Z from hy.symm ▸ z.property,rfl⟩
  let p : ↥(numericZeros g i) := ⟨a i y,mem⟩
  have hxy : x i p = y := inj i (coord i p)
  exact ⟨i,p,Subtype.ext ((congrArg (fun q => j i q) hxy).trans hy)⟩
end Q473Plus.Effect.Payload
