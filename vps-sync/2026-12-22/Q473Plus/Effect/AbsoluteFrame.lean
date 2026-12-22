import Q473Plus.Effect.PartialEquation
namespace Q473Plus.Effect.Payload
open Height
variable {K L I : Type} [Field K] [Field L] [CharZero L] [Finite I]

def NormalizedExtension : Prop :=
  ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {ι : Type} [Finite ι] (f : F →+* E) (x : ι → F),
    logHeight (fun i => f (x i)) / Module.finrank ℚ E = logHeight x / Module.finrank ℚ F

noncomputable def absolute (x : I → L) : ℝ := by
  classical
  let F := IntermediateField.adjoin ℚ (Set.range x)
  exact if h : (Set.range x).Finite ∧ NumberField F then
    letI : NumberField F := h.2
    logHeight (fun i => (⟨x i,IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩⟩ : F)) /
      Module.finrank ℚ F
  else 0

theorem absolute_in (ext : NormalizedExtension) (x : I → L) (E : IntermediateField ℚ L)
    [NumberField E] (z : I → E) (hz : ∀ i, (z i : L) = x i) :
    absolute x = logHeight z / Module.finrank ℚ E := by
  let F := IntermediateField.adjoin ℚ (Set.range x)
  have sub : F ≤ E := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact hz i ▸ (z i).property
  let e := IntermediateField.inclusion sub
  haveI : FiniteDimensional ℚ F := FiniteDimensional.of_injective e.toLinearMap e.injective
  haveI : NumberField F := NumberField.mk
  let y : I → F := fun i => ⟨x i,IntermediateField.subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  have he : (fun i => e (y i)) = z := funext fun i => Subtype.ext (hz i).symm
  have h := ext e.toRingHom y
  change logHeight (fun i => e (y i)) / _ = _ at h
  rw [he] at h
  unfold absolute
  rw [dif_pos (show (Set.range x).Finite ∧ NumberField F from ⟨Set.finite_range _,inferInstance⟩)]
  exact h.symm

theorem absolute_scale [Algebra.IsAlgebraic ℚ L] (ext : NormalizedExtension) (x : I → L)
    (c : L) (hc : c ≠ 0) : absolute (c • x) = absolute x := by
  let E := IntermediateField.adjoin ℚ (insert c (Set.range x))
  haveI : Finite (insert c (Set.range x) : Set L) := ((Set.finite_range x).insert c).to_subtype
  haveI : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (fun _ _ => Algebra.IsIntegral.isIntegral _)
  haveI : NumberField E := NumberField.mk
  let z : I → E := fun i => ⟨x i,IntermediateField.subset_adjoin ℚ _
    (Set.mem_insert_of_mem _ ⟨i,rfl⟩)⟩
  let a : E := ⟨c,IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)⟩
  have na : a ≠ 0 := fun h => hc (congrArg Subtype.val h)
  rw [absolute_in ext x E z (fun _ => rfl),absolute_in ext (c • x) E (a • z) (fun _ => rfl),
    logHeight_smul_eq_logHeight z na]
end Q473Plus.Effect.Payload
