import Q473.Division.WeilClosure
import Q473.Division.FixedFields

/-! The conjugation used for the Weil pairing identifies a closed subgroup
with the absolute Galois group of its fixed field. -/

noncomputable section
open IntermediateField
namespace Q473.Division

private abbrev galMap {F : Type} [Field F] (s : Field.absoluteGaloisGroup F) :
    AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := s

private theorem gal_ext {F : Type} [Field F] {s t : Field.absoluteGaloisGroup F}
    (h : ∀ x, galMap s x = galMap t x) : s = t :=
  AlgEquiv.ext h

variable {K : Type} [Field K] [NumberField K] (H : Subgroup (Field.absoluteGaloisGroup K))

private theorem action_apply (s : H) (x : AlgebraicClosure (fixedField H)) :
    weilClosure H (galMap (weilAction H s) x) = galMap s.val (weilClosure H x) :=
  weilClosure_action H s x

def weilActionHom : H →* Field.absoluteGaloisGroup (fixedField H) where
  toFun := weilAction H
  map_one' := by
    apply gal_ext
    intro x
    apply (weilClosure H).injective
    exact action_apply H 1 x
  map_mul' s t := by
    apply gal_ext
    intro x
    apply (weilClosure H).injective
    change weilClosure H (galMap (weilAction H (s * t)) x) =
      weilClosure H (galMap (weilAction H s) (galMap (weilAction H t) x))
    rw [action_apply, action_apply, action_apply]
    rfl

theorem weilAction_injective : Function.Injective (weilAction H) := by
  intro s t h
  apply Subtype.ext
  apply gal_ext
  intro y
  obtain ⟨x, rfl⟩ := (weilClosure H).surjective y
  rw [← action_apply, ← action_apply, h]

theorem weilAction_surjective (hc : IsClosed (H : Set (Field.absoluteGaloisGroup K))) :
    Function.Surjective (weilAction H) := by
  intro s
  let u := (weilClosure H).symm.trans ((galMap s).trans (weilClosure H))
  let t : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := u.restrictScalars K
  have ht : t ∈ H := by
    rw [← fixingSubgroup_fixedField_of_isClosed H hc]
    exact (IntermediateField.mem_fixingSubgroup_iff _ t).mpr fun x hx => u.commutes ⟨x,hx⟩
  refine ⟨⟨t, ht⟩, gal_ext fun x => (weilClosure H).injective ?_⟩
  rw [action_apply]
  change weilClosure H (galMap s ((weilClosure H).symm (weilClosure H x))) =
    weilClosure H (galMap s x)
  rw [AlgEquiv.symm_apply_apply]

/-- The evaluation at each algebraic element is locally constant. -/
private theorem continuous_orbit {F T : Type} [Field F] [TopologicalSpace T]
    (v : AlgebraicClosure F → T) (x : AlgebraicClosure F) :
    Continuous (fun s : Field.absoluteGaloisGroup F => v (galMap s x)) := by
  change Continuous (fun s : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F => v (s x))
  apply continuous_def.mpr
  intro U _
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  have ho : IsOpen {t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F | t x = x} :=
    stabilizer_isOpen_of_isIntegral (K := F) x
  have ht : Continuous (fun t : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F => s⁻¹ * t) :=
    continuous_const.mul continuous_id
  refine Filter.mem_of_superset ((ho.preimage ht).mem_nhds ?_) ?_
  · change (s⁻¹ * s) x = x
    rw [inv_mul_cancel]
    rfl
  · intro t h
    change s.symm (t x) = x at h
    change v (t x) ∈ U
    rw [← s.apply_symm_apply (t x), h]
    exact hs

/-- The graph is closed by evaluation on every element of the closure.
The projection from the product with the compact absolute Galois group
then takes the graph over each closed set to a closed set. -/
theorem continuous_weilAction : Continuous (weilAction H) := by
  letI : TopologicalSpace (AlgebraicClosure K) := ⊥
  letI : DiscreteTopology (AlgebraicClosure K) := ⟨rfl⟩
  letI : CompactSpace (Field.absoluteGaloisGroup (fixedField H)) :=
    inferInstanceAs (CompactSpace
      (AlgebraicClosure (fixedField H) ≃ₐ[fixedField H] AlgebraicClosure (fixedField H)))
  let graph := {q : H × Field.absoluteGaloisGroup (fixedField H) | weilAction H q.1 = q.2}
  have closed : IsClosed graph := by
    have heq : graph = ⋂ x : AlgebraicClosure (fixedField H),
        {q : H × Field.absoluteGaloisGroup (fixedField H) |
          galMap q.1.val (weilClosure H x) = weilClosure H (galMap q.2 x)} := by
      ext q
      simp only [graph, Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h x
        rw [← h, action_apply]
      · intro h
        exact gal_ext fun x => (weilClosure H).injective ((action_apply H q.1 x).trans (h x))
    rw [heq]
    apply isClosed_iInter
    intro x
    exact isClosed_eq
      ((continuous_orbit (F := K) id (weilClosure H x)).comp
        (continuous_subtype_val.comp continuous_fst))
      ((continuous_orbit (F := ↥(fixedField H)) (weilClosure H) x).comp continuous_snd)
  apply continuous_def.mpr
  intro U hU
  rw [← isClosed_compl_iff]
  have heq : (weilAction H ⁻¹' U)ᶜ = Prod.fst '' (graph ∩ Prod.snd ⁻¹' Uᶜ) := by
    ext s
    constructor
    · intro h
      exact ⟨(s, weilAction H s), ⟨rfl, h⟩, rfl⟩
    · rintro ⟨⟨s,t⟩, ⟨h, ht⟩, rfl⟩
      change weilAction H s = t at h
      change weilAction H s ∈ Uᶜ
      rw [h]
      exact ht
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (closed.inter (hU.isClosed_compl.preimage continuous_snd))

end Q473.Division
