import s05_1312_lift_unique

namespace Q473.CE74.Torus1312

noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : AddSubgroup V)

-- Additive maps of the quotient are canonically ℤ-linear.
def liftable : Subring (Module.End ℤ (V ⧸ L)) where
  carrier := {f | ∃ F : V →ₗ[ℝ] V,
    ∀ x, QuotientAddGroup.mk' L (F x) = f (QuotientAddGroup.mk' L x)}
  one_mem' := ⟨LinearMap.id, fun _ => rfl⟩
  zero_mem' := ⟨0, fun _ => map_zero _⟩
  add_mem' := by
    rintro f g ⟨F, hF⟩ ⟨G, hG⟩
    refine ⟨F + G, fun x => ?_⟩
    change QuotientAddGroup.mk' L (F x + G x) = f (QuotientAddGroup.mk' L x) + g (QuotientAddGroup.mk' L x)
    rw [map_add, hF, hG]
  neg_mem' := by
    rintro f ⟨F, hF⟩
    refine ⟨-F, fun x => ?_⟩
    change QuotientAddGroup.mk' L (-(F x)) = -(f (QuotientAddGroup.mk' L x))
    rw [map_neg, hF]
  mul_mem' := by
    rintro f g ⟨F, hF⟩ ⟨G, hG⟩
    refine ⟨F.comp G, fun x => ?_⟩
    change QuotientAddGroup.mk' L (F (G x)) = f (g (QuotientAddGroup.mk' L x))
    rw [hF, hG]

theorem exists_lift (f : liftable L) : ∃ F : V →ₗ[ℝ] V,
    ∀ x, QuotientAddGroup.mk' L (F x) = f.val (QuotientAddGroup.mk' L x) :=
  f.property

def chosen (f : liftable L) : V →ₗ[ℝ] V := Classical.choose (exists_lift L f)

theorem chosen_spec (f : liftable L) (x : V) :
    QuotientAddGroup.mk' L (chosen L f x) = f.val (QuotientAddGroup.mk' L x) :=
  Classical.choose_spec (exists_lift L f) x

theorem preserves (f : liftable L) (x : L) : chosen L f x ∈ L := by
  have h : QuotientAddGroup.mk' L (x : V) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr x.property
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change QuotientAddGroup.mk' L (chosen L f x) = 0
  rw [chosen_spec, h, map_zero]

def onLattice (f : liftable L) : Module.End ℤ L where
  toFun x := ⟨chosen L f x, preserves L f x⟩
  map_add' x y := Subtype.ext (map_add (chosen L f) (x : V) (y : V))
  map_smul' n x := Subtype.ext (map_zsmul (chosen L f) n (x : V))

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem chosen_eq (f : liftable L) (F : V →ₗ[ℝ] V)
    (h : ∀ x, QuotientAddGroup.mk' L (F x) = f.val (QuotientAddGroup.mk' L x)) :
    chosen L f = F :=
  lift_unique_1312 L _ _ fun x => (chosen_spec L f x).trans (h x).symm

def restriction : liftable L →+* Module.End ℤ L where
  toFun := onLattice L
  map_zero' := by
    have e := chosen_eq L 0 0 (fun _ => map_zero _)
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change chosen L 0 x = 0
    rw [e] <;> rfl
  map_one' := by
    have e := chosen_eq L 1 LinearMap.id (fun _ => rfl)
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change chosen L 1 x = (x : V)
    rw [e] <;> rfl
  map_add' f g := by
    have e : chosen L (f + g) = chosen L f + chosen L g := by
      apply chosen_eq
      intro x
      rw [LinearMap.add_apply, map_add, chosen_spec, chosen_spec] <;> rfl
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change chosen L (f + g) x = chosen L f x + chosen L g x
    rw [e] <;> rfl
  map_mul' f g := by
    have e : chosen L (f * g) = (chosen L f).comp (chosen L g) := by
      apply chosen_eq
      intro x
      rw [LinearMap.comp_apply, chosen_spec, chosen_spec] <;> rfl
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change chosen L (f * g) x = chosen L f (chosen L g x)
    rw [e] <;> rfl

theorem restriction_injective (span : Submodule.span ℝ (L : Set V) = ⊤) :
    Function.Injective (restriction L) := by
  intro f g h
  have e : chosen L f = chosen L g := by
    apply LinearMap.ext_on span
    intro x hx
    exact congrArg (fun T : Module.End ℤ L => (T ⟨x, hx⟩ : V)) h
  apply Subtype.ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective L y
  rw [← chosen_spec, ← chosen_spec, e]

end
end Q473.CE74.Torus1312
