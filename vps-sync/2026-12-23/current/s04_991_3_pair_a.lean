import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace Q473.CE74.GenericPowers
noncomputable section
set_option backward.isDefEq.respectTransparency.types false

variable {X S : Scheme.{u}} (f : X ⟶ S)

inductive PositivePower (f : X ⟶ S) : ∀ {Y : Scheme.{u}}, (Y ⟶ S) → Prop
  | one : PositivePower f f
  | next {Y : Scheme.{u}} {p : Y ⟶ S} : PositivePower f p →
      PositivePower f (pullback.snd f p ≫ p)

lemma flat_power [Smooth f] {Y : Scheme.{u}} {p : Y ⟶ S}
    (hp : PositivePower f p) : Flat p := by
  induction hp with
  | one => infer_instance
  | @next Z q hq ih =>
    haveI : Flat q := ih
    infer_instance

variable [IsIntegral S]

lemma generic_descent [Flat f] [IsIntegral (f.fiber (genericPoint S))] :
    IsIntegral X := by
  let g := S.fromSpecResidueField (genericPoint S)
  haveI : QuasiCompact g := ⟨fun _ _ _ => (Set.toFinite _).isCompact⟩
  haveI : IsDominant g := by
    rw [isDominant_iff, denseRange_iff_closure_range]
    unfold g
    rw [Scheme.range_fromSpecResidueField]
    exact (genericPoint_spec S).def
  haveI : IsSchemeTheoreticallyDominant g :=
    IsSchemeTheoreticallyDominant.of_isDominant g
  haveI : IsIntegral (pullback f g) := ‹IsIntegral (f.fiber (genericPoint S))›
  let r := pullback.fst f g
  haveI : IsSchemeTheoreticallyDominant r := by unfold r; infer_instance
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_, IsSchemeTheoreticallyDominant.isReduced r⟩
  have h := ((IrreducibleSpace.isIrreducible_univ ↥(pullback f g : Scheme.{u})).image r
    r.continuous.continuousOn).closure
  rw [Set.image_univ, r.denseRange.closure_eq] at h
  exact (irreducibleSpace_def X).mpr h

lemma generic_base [Smooth f]
    (hf : GeometricallyIntegral (f.fiberToSpecResidueField (genericPoint S)))
    {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ S)
    (k : Y ⟶ Spec (S.residueField (genericPoint S)))
    (hk : q = k ≫ S.fromSpecResidueField (genericPoint S)) :
    IsIntegral (pullback f q) := by
  have sq : IsPullback
      (pullback.lift (pullback.fst f q) (pullback.snd f q ≫ k)
        (by rw [Category.assoc, ← hk, pullback.condition]))
      (pullback.snd f q) (f.fiberToSpecResidueField (genericPoint S)) k := by
    refine .of_right (h₁₂ := pullback.fst _ _) ?_ ?_
      (IsPullback.of_hasPullback f (S.fromSpecResidueField (genericPoint S)))
    · simpa [← hk] using! (IsPullback.of_hasPullback f q)
    · simp [Scheme.Hom.fiberToSpecResidueField]
  haveI : GeometricallyIntegral (pullback.snd f q) :=
    MorphismProperty.of_isPullback sq hf
  haveI : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  exact ⟨GeometricallyIrreducible.irreducibleSpace (pullback.snd f q)
    (pullback.snd f q).isOpenMap,
    GeometricallyReduced.isReduced_of_flat_of_finite_irreducibleComponents (pullback.snd f q)⟩

lemma integral_power [Smooth f]
    (hf : GeometricallyIntegral (f.fiberToSpecResidueField (genericPoint S)))
    {Y : Scheme.{u}} {p : Y ⟶ S} (hp : PositivePower f p) :
    IsIntegral Y := by
  haveI hflat := flat_power f hp
  suffices h : IsIntegral (p.fiber (genericPoint S)) from by
    haveI := h
    exact generic_descent p
  clear hflat
  induction hp with
  | one =>
    haveI := hf
    exact GeometricallyIntegral.isIntegral_of_subsingleton (f.fiberToSpecResidueField (genericPoint S))
  | @next Z q hq ih =>
    let g := S.fromSpecResidueField (genericPoint S)
    haveI : IsIntegral (pullback q g) := ih
    haveI : IsIntegral (pullback f (pullback.fst q g ≫ q)) :=
      generic_base f hf _ (pullback.snd q g) pullback.condition
    let e := (pullbackRightPullbackFstIso q g (pullback.snd f q)).symm ≪≫
      pullbackLeftPullbackSndIso f q (pullback.fst q g)
    exact IsIntegral.of_isIso e.inv

lemma component_dominant [Smooth f]
    (hf : GeometricallyIntegral (f.fiberToSpecResidueField (genericPoint S)))
    {Y : Scheme.{u}} {p : Y ⟶ S} (hp : PositivePower f p)
    (C : Set Y) (hC : C ∈ irreducibleComponents Y) :
    Dense (p '' C) := by
  haveI : Smooth p := by
    clear hC C
    induction hp with
    | one => infer_instance
    | @next Z q hq ih =>
      haveI : Smooth q := ih
      infer_instance
  haveI := integral_power f hf hp
  rw [irreducibleComponents_eq_singleton, Set.mem_singleton_iff] at hC
  rw [hC, Set.image_univ]
  exact p.isOpenMap.isOpen_range.dense (Set.range_nonempty p)

end
end Q473.CE74.GenericPowers
