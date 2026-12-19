import Q473.CountBridge.SchemeHeightWeakLang

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.CountBridge

/-- Two nonempty opens after extension of scalars project to opens that
meet at a rational point. Its fibre has a single topological point. -/
theorem geometric_of_dense_sections {k : Type} [Field k] {X : Scheme.{0}}
    (f : X ⟶ ptSpec k) [IrreducibleSpace X] (hd : Dense (sectionPoints f)) :
    GeometricallyIrreducible f := by
  refine ⟨geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms.mpr ?_⟩
  intro L _ _
  let g := Spec.algebraMap k L
  let p := pullback.fst f g
  obtain ⟨x, _⟩ := p.surjective (Classical.arbitrary X)
  have : Nonempty ↥(pullback f g) := ⟨x⟩
  have : Subsingleton (ptSpec k) := ⟨fun _ _ =>
    (specOrderIsoPrimeSpectrum (CommRingCat.of k)).injective
      (Subsingleton.elim (α := PrimeSpectrum k) _ _)⟩
  have : Subsingleton (ptSpec L) := ⟨fun _ _ =>
    (specOrderIsoPrimeSpectrum (CommRingCat.of L)).injective
      (Subsingleton.elim (α := PrimeSpectrum L) _ _)⟩
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set ↥(pullback f g))
  refine ⟨Set.univ_nonempty, ?_⟩
  intro U V ho hv hu hn
  rw [Set.univ_inter] at hu hn ⊢
  have h := nonempty_preirreducible_inter (p.isOpenMap U ho) (p.isOpenMap V hv)
    (hu.image p) (hn.image p)
  obtain ⟨z, ⟨⟨u, uU, eu⟩, ⟨v, vV, ev⟩⟩, s, hs, hz⟩ :=
    dense_iff_inter_open.mp hd _ ((p.isOpenMap U ho).inter (p.isOpenMap V hv)) h
  obtain ⟨a, ea⟩ := preimage_section_range f g s hs
    (show u ∈ p ⁻¹' Set.range s by rw [Set.mem_preimage, eu]; exact hz)
  obtain ⟨b, eb⟩ := preimage_section_range f g s hs
    (show v ∈ p ⁻¹' Set.range s by rw [Set.mem_preimage, ev]; exact hz)
  refine ⟨u, uU, ?_⟩
  rw [← ea, Subsingleton.elim a b, eb]
  exact vV

theorem WeakLang.projective (lang : WeakLang) :
    LangFor ProjectiveGeneralTypeTarget := by
  intro S X x h
  cases h with
  | @of_model k _ _ X x g hp =>
    let : IsIntegral X := g.integral
    intro hd
    exact lang k X x (geometric_of_dense_sections x hd) hp g hd

end Q473.CountBridge
