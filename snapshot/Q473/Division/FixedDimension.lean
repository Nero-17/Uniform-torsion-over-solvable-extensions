import Q473.Division.Dimension
import Q473.Division.Retraction
import Q473.Division.RangeOrder
import Q473.Variety.Analytic

/-! On a surjective map split up to n, both composites are multiplication
by n. Comparing the (n+1)-torsion in each direction recovers equality
of dimensions without assuming an isogeny dimension formula. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.Main

namespace Q473.Division

variable {K : Type} [Field K] [NumberField K]

private def fixedClosureIso (F : IntermediateField K (AlgebraicClosure K)) :
    Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure K)))) ≅
      geometricSpec ↥F := by
  letI : IsAlgClosure F (AlgebraicClosure K) :=
    ⟨inferInstance, ⟨fun x => (show IsAlgebraic K x from
      Algebra.IsAlgebraic.isAlgebraic x).tower_top F⟩⟩
  let a := IsAlgClosure.equiv F (AlgebraicClosure F) (AlgebraicClosure K)
  let e := a.toRingEquiv.toCommRingCatIso
  let i : Spec (.of (AlgebraicClosure K)) ≅ Spec (.of (AlgebraicClosure F)) :=
    { hom := Spec.map e.hom
      inv := Spec.map e.inv
      hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
      inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id] }
  refine Over.isoMk i ?_
  change Spec.map (CommRingCat.ofHom a.toAlgHom.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure F))) =
    Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure K)))
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact a.commutes

private def fixedClosureEquiv (F : IntermediateField K (AlgebraicClosure K))
    (Y : AbelianVariety F) :
    Y.sections (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure K))))) ≃+
      Y.Points where
  toFun := Y.restrict (fixedClosureIso F).inv
  invFun := Y.restrict (fixedClosureIso F).hom
  left_inv x := by rw [← Y.restrict_comp, Iso.hom_inv_id, Y.restrict_id]
  right_inv x := by rw [← Y.restrict_comp, Iso.inv_hom_id, Y.restrict_id]
  map_add' := (Y.restrict (fixedClosureIso F).inv).map_add

theorem split_dimension_kernel
    {F : IntermediateField K (AlgebraicClosure K)}
    {B : AbelianVariety (AlgebraicClosure K)} {Y : AbelianVariety F}
    (hB : AnalyticUniformisation B) (hY : AnalyticUniformisation Y)
    (i : B.sections (CMBasePoint (AlgebraicClosure K)) →+
      Y.sections (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure K))))))
    (r : Y.sections (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap F (AlgebraicClosure K))))) →+
      B.sections (CMBasePoint (AlgebraicClosure K)))
    (n : ℕ) (hn : 0 < n) (hr : ∀ x, r (i x) = n • x) (hi : Function.Surjective i) :
    B.dim = Y.dim ∧ Finite i.ker := by
  obtain ⟨ι, a, _⟩ := hB
  obtain ⟨j, b, _⟩ := hY
  let e := fixedClosureEquiv F Y
  let f : B.Points →+ Y.Points :=
    e.toAddMonoidHom.comp (i.comp B.closedBaseEquiv.symm.toAddMonoidHom)
  let g : Y.Points →+ B.Points :=
    B.closedBaseEquiv.toAddMonoidHom.comp (r.comp e.symm.toAddMonoidHom)
  have hgf (x : B.Points) : g (f x) = n • x := by
    change B.closedBaseEquiv (r (e.symm (e (i (B.closedBaseEquiv.symm x))))) = _
    rw [e.symm_apply_apply, hr, map_nsmul, AddEquiv.apply_symm_apply]
  have hfs : Function.Surjective f :=
    e.surjective.comp (hi.comp B.closedBaseEquiv.symm.surjective)
  have hfg (y : Y.Points) : f (g y) = n • y := by
    obtain ⟨x, rfl⟩ := hfs y
    rw [hgf, map_nsmul]
  constructor
  · obtain ⟨hf, hc⟩ := B.division_card_eq ι a (n+1) (Nat.succ_pos n)
    obtain ⟨hg, hd⟩ := Y.division_card_eq j b (n+1) (Nat.succ_pos n)
    have he := Nat.le_antisymm (division_card_le_of_retraction f g n hgf)
      (division_card_le_of_retraction g f n hfg)
    rw [hc, hd] at he
    have hexp := (pow_right_strictMono₀ (show (1 : ℕ) < n+1 by omega)).injective he
    omega
  · have := (B.division_card_eq ι a n hn).1
    let k : i.ker → ↥(division B.Points n) := fun x => ⟨B.closedBaseEquiv x.val, by
      change n • B.closedBaseEquiv x.val = 0
      rw [← map_nsmul, ← hr, show i x.val = 0 from x.property, map_zero, map_zero]⟩
    exact Finite.of_injective k (fun _ _ h =>
      Subtype.ext (B.closedBaseEquiv.injective (congrArg Subtype.val h)))

end Q473.Division

