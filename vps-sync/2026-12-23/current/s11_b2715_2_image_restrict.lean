import s11_b2715_2_component
import s11_b2715_2_level3

namespace Q473.ImageRestrict2715

open MulAction Q473.Component2715 Q473.LevelThree2715

variable {A G X : Type*} [Group A] [Group G] [MulAction A X] {n : ℕ}
    (M : Subgroup A) (x : X) (R : A →* Matrix.GeneralLinearGroup (Fin n) ℤ)

noncomputable def Gamma : Subgroup A :=
  M ⊓ stabilizer A x ⊓ levelThree R

theorem finite_and_restrict (hx : (orbit A x).Finite)
    (ρ : G →* A) (K : Subgroup G)
    (hM : K ≤ M.comap ρ)
    (hxK : K ≤ (stabilizer A x).comap ρ)
    (hR : K ≤ (levelThree R).comap ρ) :
    ((Gamma M x R).subgroupOf M).FiniteIndex ∧
      ∃ f : K →* Gamma M x R, (Gamma M x R).subtype.comp f = ρ.comp K.subtype := by
  haveI : (stabilizer A x).FiniteIndex := (componentIndex A x hx).1
  haveI : (levelThree R).FiniteIndex := Q473.LevelThree2715.finiteIndex R
  constructor
  · have h : (stabilizer A x ⊓ levelThree R).subgroupOf M ≤
        (Gamma M x R).subgroupOf M := by
      intro a ha
      change (a.val ∈ stabilizer A x ∧ a.val ∈ levelThree R) at ha
      exact ⟨⟨a.property, ha.1⟩, ha.2⟩
    exact Subgroup.finiteIndex_of_le h
  · let f : K →* Gamma M x R :=
      (ρ.comp K.subtype).codRestrict (Gamma M x R) (fun a =>
        ⟨⟨hM a.property, hxK a.property⟩, hR a.property⟩)
    refine ⟨f, ?_⟩
    exact DFunLike.ext _ _ (fun _ => rfl)

end Q473.ImageRestrict2715
