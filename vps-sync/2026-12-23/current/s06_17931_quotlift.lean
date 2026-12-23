import Mathlib

namespace Q473.QuotLift17931

variable {X : Type*} [AddCommGroup X] (W : AddSubgroup X)
variable (ℓ n : ℕ) (kill : ∀ w ∈ W, ℓ ^ n • w = (0 : X))

def timesPower : X →+ X where
  toFun x := ℓ ^ n • x
  map_zero' := smul_zero _
  map_add' x y := smul_add _ x y

def back (h : ∀ w ∈ W, ℓ ^ n • w = (0 : X)) : X ⧸ W →+ X :=
  QuotientAddGroup.lift W (timesPower ℓ n) (fun w hw => h w hw)

def induced (σ : X →+ X) (stable : ∀ w ∈ W, σ w ∈ W) : X ⧸ W →+ X ⧸ W :=
  QuotientAddGroup.lift W ((QuotientAddGroup.mk' W).comp σ)
    (fun w hw => (QuotientAddGroup.eq_zero_iff (σ w)).mpr (stable w hw))

theorem quotient_data :
    (QuotientAddGroup.mk' W).ker = W ∧
    Function.Surjective (QuotientAddGroup.mk' W) ∧
    (∀ x : X, back W ℓ n kill (QuotientAddGroup.mk' W x) = ℓ ^ n • x) ∧
    (∀ y : X ⧸ W, QuotientAddGroup.mk' W (back W ℓ n kill y) = ℓ ^ n • y) ∧
    (∀ σ : X →+ X, ∀ stable : ∀ w ∈ W, σ w ∈ W,
      (∀ x : X, induced W σ stable (QuotientAddGroup.mk' W x) =
        QuotientAddGroup.mk' W (σ x)) ∧
      (∀ y : X ⧸ W, back W ℓ n kill (induced W σ stable y) =
        σ (back W ℓ n kill y))) := by
  refine ⟨?_, QuotientAddGroup.mk'_surjective W, fun x => rfl, ?_, ?_⟩
  · ext x
    exact QuotientAddGroup.eq_zero_iff x
  · intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective W y
    exact map_nsmul (QuotientAddGroup.mk' W) (ℓ ^ n) x
  · intro σ stable
    refine ⟨fun x => rfl, ?_⟩
    intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective W y
    exact (map_nsmul σ (ℓ ^ n) x).symm

theorem back_surjective_iff :
    Function.Surjective (back W ℓ n kill) ↔
      Function.Surjective (fun x : X => ℓ ^ n • x) := by
  constructor
  · intro h x
    obtain ⟨y,hy⟩ := h x
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective W y
    exact ⟨z,hy⟩
  · intro h x
    obtain ⟨z,hz⟩ := h x
    exact ⟨QuotientAddGroup.mk' W z,hz⟩

end Q473.QuotLift17931
