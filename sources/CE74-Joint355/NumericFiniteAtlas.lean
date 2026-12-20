import NumericAffine
import NumericField
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas PrimeSpectrum GeometricFamily

set_option backward.isDefEq.respectTransparency false in
theorem numericFiniteAtlas {K : Type} [Field K] [NumberField K] [DecidableEq K] {T : Scheme.{0}}
    (t : T ⟶ Spec (CommRingCat.of K)) [IsProper t] (Z : Set T) (cl : IsClosed Z) :
    ∃ (I : Type) (_ : Fintype I) (n m : I → ℕ)
      (g : ∀ i, Fin (m i) → Formula K (Fin (n i))), NumericAtlas g Z := by
  classical
  have := QuasiCompact.compactSpace_of_compactSpace t
  let C := T.affineCover.finiteSubcover
  let U := fun i : C.I₀ => (C.f i).opensRange
  have aff (i : C.I₀) : IsAffineOpen (U i) := by
    have : IsAffine (C.X i) := by
      unfold C
      erw [T.affineCover.finiteSubcover_X i]
      apply Scheme.isAffine_affineCover
    exact isAffineOpen_opensRange _
  choose n m g a inj eq using fun i => numericAffine t (U i) (aff i) Z cl
  letI := Fintype.ofFinite C.I₀
  refine ⟨C.I₀,inferInstance,n,m,g,?_⟩
  have cover (z : T) : ∃ i, ∃ x, (aff i).fromSpec x = z := by
    have hz : z ∈ iSup U := by rw [show iSup U = ⊤ from C.iSup_opensRange]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    refine ⟨i,?_⟩
    exact (show z ∈ Set.range (aff i).fromSpec by rw [(aff i).range_fromSpec]; exact hi)
  exact numericPatch (U := fun i => Spec Γ(T,U i)) g (fun i => (aff i).fromSpec) a Z inj cover eq
end Q473Plus.Effect.Payload

