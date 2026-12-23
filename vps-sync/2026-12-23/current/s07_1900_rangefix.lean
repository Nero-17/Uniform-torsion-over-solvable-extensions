import Q473.Main.Fixed

namespace Q473.RangeFix1900
open Matrix
open scoped commutatorElement

theorem derived_image {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) (n : ℕ) :
    Subgroup.derivedSeries H n = (Subgroup.derivedSeries G n).map f := by
  induction n with
  | zero =>
    change (⊤ : Subgroup H) = (⊤ : Subgroup G).map f
    apply le_antisymm _ le_top
    intro y _
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, Subgroup.mem_top x, rfl⟩
  | succ n ih =>
    change ⁅Subgroup.derivedSeries H n, Subgroup.derivedSeries H n⁆ =
      (⁅Subgroup.derivedSeries G n, Subgroup.derivedSeries G n⁆ : Subgroup G).map f
    rw [Subgroup.map_commutator, ih]

theorem range_fix {Γ : Type*} [Group Γ] {g ℓ : ℕ}
    (A : Γ →* (Matrix (Fin (2*g)) (Fin (2*g)) (ZMod ℓ))ˣ)
    (h : ℕ) (v : Fin (2*g) → ZMod ℓ) (hv : v ≠ 0)
    (fixed : ∀ s ∈ Subgroup.derivedSeries Γ h, (A s).val *ᵥ v = v) :
    ∃ B : A.range →* Matrix (Fin (2*g)) (Fin (2*g)) (ZMod ℓ),
      (∀ s, B (A.rangeRestrict s) = (A s).val) ∧
      Subgroup.derivedSeries A.range h =
        (Subgroup.derivedSeries Γ h).map A.rangeRestrict ∧
      v ≠ 0 ∧ ∀ t ∈ Subgroup.derivedSeries A.range h, B t *ᵥ v = v := by
  have he := derived_image A.rangeRestrict A.rangeRestrict_surjective h
  refine ⟨{ toFun := fun t => t.val.val
            map_one' := rfl
            map_mul' := fun _ _ => rfl }, fun _ => rfl, he, hv, ?_⟩
  intro t ht
  rw [he] at ht
  obtain ⟨s, hs, rfl⟩ := ht
  exact fixed s hs

end Q473.RangeFix1900
