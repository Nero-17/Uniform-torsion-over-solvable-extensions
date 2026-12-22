import Mathlib
open PrimeSpectrum Topology TensorProduct RingHom
namespace Q473Plus.Dominance
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]
noncomputable def quotFiber (p : PrimeSpectrum A) (s : S) :
    ↥((@Subtype.val _ (fun x => x ∈ comap (algebraMap A S) ⁻¹' {p})) ⁻¹'
      (basicOpen s : Set (PrimeSpectrum S))ᶜ) ≃ₜ
      PrimeSpectrum (p.asIdeal.Fiber (S ⧸ Ideal.span {s})) := by
  let I := Ideal.span ({s} : Set S)
  let q := Ideal.Quotient.mk I
  let F := comap (algebraMap A S) ⁻¹' {p}
  let G := comap (algebraMap A (S ⧸ I)) ⁻¹' {p}
  let Z : Set F := Subtype.val ⁻¹' (basicOpen s : Set (PrimeSpectrum S))ᶜ
  let a : Z → PrimeSpectrum S := fun x => x.val.val
  let b : G → PrimeSpectrum S := fun y => comap q y.val
  have ha : IsEmbedding a := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hb : IsEmbedding b :=
    (isClosedEmbedding_comap_of_surjective _ q Ideal.Quotient.mk_surjective).isEmbedding.comp
      IsEmbedding.subtypeVal
  have hr : Set.range (comap q) = (basicOpen s : Set (PrimeSpectrum S))ᶜ := by
    rw [range_comap_of_surjective _ q Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      zeroLocus_span]
    ext x
    simp [mem_zeroLocus]
  have h : Set.range a = Set.range b := by
    ext x
    constructor
    · rintro ⟨⟨⟨x,hx⟩,hz⟩,rfl⟩
      have hrx : x ∈ Set.range (comap q) := by rw [hr]; exact hz
      obtain ⟨y,hy⟩ := hrx
      refine ⟨⟨y,?_⟩,hy⟩
      change comap (algebraMap A (S ⧸ I)) y = p
      rw [← Ideal.Quotient.mk_comp_algebraMap, comap_comp, Function.comp_apply, hy]
      exact hx
    · rintro ⟨⟨y,hy⟩,rfl⟩
      have hp : comap q y ∈ F := by
        change comap (algebraMap A (S ⧸ I)) y = p at hy
        rw [← Ideal.Quotient.mk_comp_algebraMap, comap_comp] at hy
        exact hy
      exact ⟨⟨⟨_,hp⟩,show comap q y ∈ (basicOpen s : Set (PrimeSpectrum S))ᶜ from
        hr ▸ Set.mem_range_self y⟩,rfl⟩
  exact ha.toHomeomorph.trans ((Homeomorph.setCongr h).trans
    (hb.toHomeomorph.symm.trans (preimageHomeomorphFiber A (S ⧸ I) p)))

theorem quotFiber_dim (p : PrimeSpectrum A) (s : S) :
    topologicalKrullDim ↥((@Subtype.val _ (fun x => x ∈ comap (algebraMap A S) ⁻¹' {p})) ⁻¹'
      (basicOpen s : Set (PrimeSpectrum S))ᶜ) =
      ringKrullDim (p.asIdeal.ResidueField ⊗[A] (S ⧸ Ideal.span {s})) := by
  exact (IsHomeomorph.topologicalKrullDim_eq _ (quotFiber p s).isHomeomorph).trans
    (topologicalKrullDim_eq_ringKrullDim _)
#print axioms quotFiber_dim
end Q473Plus.Dominance
