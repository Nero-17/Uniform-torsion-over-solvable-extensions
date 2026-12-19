import Q473Plus.Effect.SectionField
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {K S : Type} [Field K] [Field S] [Algebra K S] {d : ℕ}

theorem algebraic_full_dimension (B : IntermediateField K S)
    (hs : Algebra.trdeg K S = d) (hb : Algebra.trdeg K B = d) :
    Algebra.IsAlgebraic B S := by
  have eq := trdeg_add_eq K B (A := S)
  rw [hs,hb] at eq
  apply trdeg_eq_zero_iff.mp
  by_contra ne
  have h : 1 ≤ Algebra.trdeg B S := Cardinal.one_le_iff_ne_zero.mpr ne
  have bad := (add_le_add_right h (d : Cardinal)).trans_eq eq
  have lt : (d : Cardinal) < (d : Cardinal) + 1 := by exact_mod_cast Nat.lt_succ_self d
  exact lt.not_ge bad

variable {X : Scheme.{0}} [IsIntegral X] (π : X ⟶ Spec (CommRingCat.of K)) (D : X.Modules)

def fullImageDimension (d : ℕ) : Prop :=
  letI := baseField π
  ∃ m : ℕ, 0 < m ∧
    Algebra.trdeg K (IntermediateField.adjoin K (allSectionRatios (linePower D m))) = d

theorem system_of_full_image (V : X.Opens) [Nonempty V] (hv : genericPoint X ∈ V)
    (g : SheafOfModules.over D V ≅ SheafOfModules.unit _) (hd : 0 < d)
    (tr : letI := baseField π
          Algebra.trdeg K X.functionField = d)
    (full : fullImageDimension π D d) : genericallyFiniteSystem π D := by
  letI := baseField π
  obtain ⟨m,hm,eq⟩ := full
  let M := linePower D m
  have ne : (allSectionRatios M).Nonempty := by
    by_contra h
    have emp := Set.not_nonempty_iff_eq_empty.mp h
    change Algebra.trdeg K (IntermediateField.adjoin K (allSectionRatios M)) = _ at eq
    rw [emp,IntermediateField.adjoin_empty,trdeg_eq_zero] at eq
    exact (show (0 : Cardinal) < d by exact_mod_cast hd).ne eq
  obtain ⟨_,s,nz,_⟩ := ne
  refine ⟨m,hm,s,?_,?_⟩
  · intro h
    apply nz
    rw [h,genericValue,map_zero]
  · have a := algebraic_full_dimension _ tr eq
    rw [ratio_field M V hv (powerTriv D V g m) π s nz] at a
    exact a
end
end Q473Plus.Effect.Payload
