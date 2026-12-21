import Mathlib

namespace Q473Plus.Cad

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 3) V] [Module (ZMod 3) W]

def weilTableOrbit2970 (V : Type) [AddCommGroup V] [Module (ZMod 3) V] :
    Setoid (V → V → ZMod 3) where
  r p q := ∃ g : V ≃ₗ[ZMod 3] V, ∀ x y, p x y = q (g x) (g y)
  iseqv := by
    constructor
    · intro p
      exact ⟨LinearEquiv.refl _ _, fun _ _ => rfl⟩
    · rintro p q ⟨g, h⟩
      refine ⟨g.symm, fun x y => ?_⟩
      simpa using (h (g.symm x) (g.symm y)).symm
    · rintro p q r ⟨g, h⟩ ⟨k, t⟩
      exact ⟨g.trans k, fun x y => (h x y).trans (t (g x) (g y))⟩

theorem finite_weil_table_representatives2970 [_root_.Finite V]
    {A : Type*} (p : A → V → V → ZMod 3) :
    _root_.Finite (V → V → ZMod 3) ∧
    ∃ S : Set A, S.Finite ∧
      (∀ a, ∃ b ∈ S, ∃ g : V ≃ₗ[ZMod 3] V, ∀ x y, p a x y = p b (g x) (g y)) ∧
      ∀ a ∈ S, ∀ b ∈ S, (∃ g : V ≃ₗ[ZMod 3] V, ∀ x y, p a x y = p b (g x) (g y)) → a = b := by
  classical
  letI := Fintype.ofFinite V
  refine ⟨inferInstance, ?_⟩
  let key (a : A) := Quotient.mk (weilTableOrbit2970 V) (p a)
  let pick (i : Set.range key) : A := Classical.choose i.property
  have spec (i : Set.range key) : key (pick i) = i.val := Classical.choose_spec i.property
  refine ⟨Set.range pick, Set.finite_range pick, ?_, ?_⟩
  · intro a
    let i : Set.range key := ⟨key a, a, rfl⟩
    exact ⟨pick i, ⟨i, rfl⟩, Quotient.exact (spec i).symm⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    have he : key (pick i) = key (pick j) := Quotient.sound h
    rw [spec, spec] at he
    exact congrArg pick (Subtype.ext he)

theorem weil_table_branch_collision2970 {L : Type}
    (enc : (V ≃ₗ[ZMod 3] W) → L) (inj : Function.Injective enc)
    (e e' : V ≃ₗ[ZMod 3] W) (pair : W → W → ZMod 3)
    (v v' : (V ≃ₗ[ZMod 3] V) → L)
    (collision : ∃ g : V ≃ₗ[ZMod 3] V,
      (∀ j : V ≃ₗ[ZMod 3] V, enc (j.trans e) = enc ((g * j).trans e')) ∧
      ∀ j, v j = v' (g * j)) :
    ∃ g : V ≃ₗ[ZMod 3] V, (∀ j, v j = v' (g * j)) ∧
      ∀ x y, pair (e x) (e y) = pair (e' (g x)) (e' (g y)) := by
  obtain ⟨g, h, hv⟩ := collision
  have he := inj (h 1)
  rw [mul_one] at he
  have eq (x : V) : e x = e' (g x) := DFunLike.congr_fun he x
  exact ⟨g, hv, fun x y => congrArg₂ pair (eq x) (eq y)⟩

end Q473Plus.Cad
