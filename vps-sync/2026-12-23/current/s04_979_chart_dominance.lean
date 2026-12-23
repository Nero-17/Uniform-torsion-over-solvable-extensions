import s04_979_graph_density
import A979

open AlgebraicGeometry TopologicalSpace
open Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

namespace Q473.CE74.Elimination979

variable {A K L ι : Type} [CommRing A] [Field K] [Field L] [Algebra L A]
    (D : A) (j : A →+* K) (hj : Function.Injective j) (hd : D ≠ 0)
    (num : ι → A) (I : Ideal (MvPolynomial ι L)) [I.IsPrime]
    (relations : I ≤ RingHom.ker (graph D num))
    (kernelEq : RingHom.ker ((fraction D j hj hd).comp (graph (L := L) D num)) = I)
    {W Y : Scheme.{0}} [IsIntegral Y] (p : W.PartialMap Y)
    (U : Opens p.domain) (V : Opens Y) (hne : (V : Set Y).Nonempty)
    (src : PrimeSpectrum (Localization.Away D) ≃ₜ U)
    (tgt : V ≃ₜ ↥(PrimeSpectrum.zeroLocus I))
    (lands : ∀ x, p.hom (src x).val ∈ V)
    (comm : ∀ x, (tgt ⟨p.hom (src x).val, lands x⟩).val =
      PrimeSpectrum.comap (graph (L := L) D num) x)

include relations kernelEq hne comm in
theorem chartDominant : IsDominant p.hom := by
  let q : PrimeSpectrum (Localization.Away D) → V :=
    fun x => ⟨p.hom (src x).val, lands x⟩
  have hc := (dominant_iff D j hj hd num I relations).mpr kernelEq
  have de : DenseRange (tgt ∘ q) := by
    have e : Subtype.val ∘ (tgt ∘ q) =
        PrimeSpectrum.comap (graph (L := L) D num) := funext comm
    intro z
    change z ∈ closure (Set.range (tgt ∘ q))
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,
      ← Set.range_comp, e, hc]
    exact z.property
  have dq : DenseRange q := by
    have h := tgt.symm.surjective.denseRange.comp de tgt.symm.continuous
    have eq : tgt.symm ∘ (tgt ∘ q) = q := funext fun x => tgt.symm_apply_apply (q x)
    rw [eq] at h
    exact h
  have dv : DenseRange (fun z : V => (z : Y)) :=
    (V.isOpen.dense hne).denseRange_val
  have d := dv.comp dq continuous_subtype_val
  constructor
  intro y
  refine closure_mono ?_ (d y)
  rintro _ ⟨x, rfl⟩
  exact ⟨(src x).val, rfl⟩

include relations kernelEq hne comm in
theorem chartExceptional (C : Set Y) (closed : IsClosed C) (proper : C ≠ Set.univ)
    (points : Set W)
    (maps : ∀ x : p.domain, p.domain.ι x ∈ points → p.hom x ∈ C) :
    ∃ Z : Set W, IsClosed Z ∧ Z ≠ Set.univ ∧ points ⊆ Z ∧
      (Set.range p.domain.ι)ᶜ ⊆ Z := by
  letI : IsDominant p.hom :=
    chartDominant D j hj hd num I relations kernelEq p U V hne src tgt lands comm
  exact ce979_exceptional_pullback p C closed proper points maps

end Q473.CE74.Elimination979

#print axioms Q473.CE74.Elimination979.chartExceptional
