import Q473Plus.Effect.RatioDimension
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

theorem volume_actual_ratio_dimension {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of ℂ)) (D : X.Modules) {d j : ℕ} (hj : 0 < j)
    (tr : letI := baseField π
          Algebra.trdeg ℂ X.functionField = d)
    (e : stalkSpace (linePower D j) (genericPoint X) ≃ₗ[X.functionField] X.functionField)
    (S : Set X.functionField)
    (lift : S ⊆ Set.range (e ∘ genericValue (linePower D j)))
    (h : S) (hn : h.val ≠ 0)
    (gen : letI := baseField π
           IntermediateField.adjoin ℂ (Set.range fun t : S => t.val / h.val) = ⊤) :
    ratioDimension π D = d := by
  letI := baseField π
  cases j with
  | zero => omega
  | succ m =>
    let F := fun i : ℕ => IntermediateField.adjoin ℂ (allSectionRatios (linePower D (i+1)))
    change (⨆ i, Algebra.trdeg ℂ (F i)) = d
    refine le_antisymm (ciSup_le fun i => ?_) ?_
    · exact (trdeg_le_of_injective (F i).val (F i).val.injective).trans_eq tr
    have full : ⊤ ≤ F m := by
      rw [← gen]
      apply IntermediateField.adjoin_le_iff.mpr
      rintro _ ⟨t, rfl⟩
      obtain ⟨s, hs⟩ := lift h.property
      obtain ⟨w, hw⟩ := lift t.property
      change e (genericValue _ s) = h.val at hs
      change e (genericValue _ w) = t.val at hw
      apply IntermediateField.subset_adjoin
      refine ⟨s, ?_, w, ?_⟩
      · intro hz
        exact hn (hs.symm.trans (by rw [hz, map_zero]))
      · change genericValue _ w = (t.val / h.val) • genericValue _ s
        apply e.injective
        rw [map_smul, smul_eq_mul, hs, hw, div_mul_cancel₀ _ hn]
    let back : X.functionField →ₐ[ℂ] F m :=
      { toFun := fun x => ⟨x, full (show x ∈ (⊤ : IntermediateField ℂ X.functionField) from trivial)⟩
        map_zero' := rfl
        map_one' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    exact (tr.symm.le.trans (trdeg_le_of_injective back back.injective)).trans
      (le_ciSup (f := fun i => Algebra.trdeg ℂ (F i)) Cardinal.bddAbove_of_small m)

#print axioms volume_actual_ratio_dimension
end Q473Plus.Effect.Payload
