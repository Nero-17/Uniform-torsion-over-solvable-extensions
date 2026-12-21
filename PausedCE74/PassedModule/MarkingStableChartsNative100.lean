import MarkingSpectrumCoverNative98
namespace Q473Plus.Lie.Grid.Model
open MvPolynomial
variable {F E : Type} [Group F] [Fintype F] [Field E] [Infinite E]

open AlgebraicGeometry
abbrev MarkingCharts100 (F E : Type) [Group F] [Field E] :=
  {P : MvPolynomial F E //
    (∀ t : PrimeSpectrum (MvPolynomial F E), t ∈ PrimeSpectrum.basicOpen P → markingFreePrime98 t) ∧
    ∀ u : F, rename (fun x => u*x) P = P}

noncomputable def markingOpen100 (F E : Type) [Group F] [Field E] :
    (Spec (CommRingCat.of (MvPolynomial F E))).Opens :=
  ⨆ P : MarkingCharts100 F E, PrimeSpectrum.basicOpen P.val

theorem marking_mem_open100 (q : PrimeSpectrum (MvPolynomial F E)) :
    q ∈ markingOpen100 F E ↔ markingFreePrime98 q := by
  change q ∈ (⨆ P : MarkingCharts100 F E, PrimeSpectrum.basicOpen P.val :
    TopologicalSpace.Opens (PrimeSpectrum (MvPolynomial F E))) ↔ markingFreePrime98 q
  refine TopologicalSpace.Opens.mem_iSup.trans ?_
  constructor
  · rintro ⟨P,hq⟩
    exact P.property.1 q hq
  · intro hq
    obtain ⟨P,hp,hs,ht⟩ := (marking_spectrum_cover98 q).mp hq
    exact ⟨⟨P,hs,ht⟩,hp⟩

#print axioms marking_mem_open100
end Q473Plus.Lie.Grid.Model
