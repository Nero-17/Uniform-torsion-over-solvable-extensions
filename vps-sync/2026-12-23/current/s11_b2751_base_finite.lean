import Mathlib

namespace Q473.CE74.BaseFinite2751
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {V C : Scheme.{0}} (π : V ⟶ C) [IsFinite π]
  (c : Spec (CommRingCat.of ℂ) ⟶ C)

/-- The pullback projection is finite even if the coefficient image has not
been given a presentation. A lift determines its closed point in that fibre. -/
theorem baseFinite :
    {v : Spec (CommRingCat.of ℂ) ⟶ V | v ≫ π = c}.Finite := by
  let t := IsLocalRing.closedPoint ℂ
  let p := pullback.snd π c
  let L := {v : Spec (CommRingCat.of ℂ) ⟶ V | v ≫ π = c}
  let sectionOf (v : L) : Spec (CommRingCat.of ℂ) ⟶ pullback π c :=
    pullback.lift v.val (𝟙 _) (v.property.trans (Category.id_comp c).symm)
  have hs (v : L) : sectionOf v ≫ p = 𝟙 _ := by
    unfold sectionOf p
    exact pullback.lift_snd _ _ _
  have hf (v : L) : sectionOf v ≫ pullback.fst π c = v.val := by
    unfold sectionOf
    exact pullback.lift_fst _ _ _
  have fin := (pullback.snd π c).finite_preimage_singleton t
  letI := fin.to_subtype
  let point : L → ↥((pullback.snd π c) ⁻¹' {t}) :=
    fun v => ⟨sectionOf v t, by
      change (sectionOf v ≫ p) t = t
      rw [hs]
      rfl⟩
  have inj : Function.Injective point := by
    intro x y e
    have h : sectionOf x = sectionOf y :=
      ext_of_apply_closedPoint_eq (pullback.snd π c) (hs x) (hs y)
        (congrArg Subtype.val e)
    exact Subtype.ext ((hf x).symm.trans ((congrArg (fun a => a ≫ pullback.fst π c) h).trans (hf y)))
  exact Set.finite_coe_iff.mp (Finite.of_injective point inj)

/-- Restriction is an injection into the old fibre. No finiteness claim
for the composite of an arbitrary open immersion and the finite map is needed. -/
theorem baseFiniteOpen (W : V.Opens) :
    {w : Spec (CommRingCat.of ℂ) ⟶ W.toScheme | w ≫ W.ι ≫ π = c}.Finite := by
  let inc := fun w : Spec (CommRingCat.of ℂ) ⟶ W.toScheme => w ≫ W.ι
  have hinj : Function.Injective inc := fun _ _ h => (cancel_mono W.ι).mp h
  have fin := (baseFinite π c).preimage hinj.injOn
  exact fin.subset (by
    intro w hw
    change (w ≫ W.ι) ≫ π = c
    rw [Category.assoc]
    exact hw)

theorem baseFiniteEtaleOpen [Etale π] (W : V.Opens) :
    {w : Spec (CommRingCat.of ℂ) ⟶ W.toScheme | w ≫ W.ι ≫ π = c}.Finite :=
  baseFiniteOpen π c W

end Q473.CE74.BaseFinite2751
