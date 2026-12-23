import Q473.Main.Fixed

namespace Q473.MatrixUnique1923
open Q473.Main Matrix

variable {Γ X : Type*} [Group Γ] [AddCommGroup X]
  {ℓ g : ℕ} [Fact ℓ.Prime] [Module (ZMod ℓ) (division X ℓ)]

def R (ℓ : ℕ) [Fact ℓ.Prime] [Module (ZMod ℓ) (division X ℓ)]
    (σ : X ≃+ X) : Module.End (ZMod ℓ) (division X ℓ) :=
  let f : division X ℓ →+ division X ℓ :=
    { toFun := fun x => ⟨σ x, by
        change ℓ • σ (x : X) = 0
        rw [← map_nsmul, show ℓ • (x : X) = 0 from x.property, map_zero]⟩
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y => Subtype.ext (map_add σ (x : X) (y : X)) }
  f.toZModLinearMap ℓ

variable (a : Γ → (X ≃+ X))
  (b : Module.Basis (Fin (2*g)) (ZMod ℓ) (division X ℓ))
  (A B : Γ →* (Matrix (Fin (2*g)) (Fin (2*g)) (ZMod ℓ))ˣ)

theorem matrix_iff :
    (∀ s (x y : division X ℓ), a s x = (y : X) →
      (A s).val *ᵥ b.equivFun x = b.equivFun y) ↔
    ∀ s, (A s).val = LinearMap.toMatrix' (b.equivFun.toLinearMap.comp
      ((R ℓ (a s)).comp b.equivFun.symm.toLinearMap)) := by
  let M (s : Γ) := LinearMap.toMatrix' (b.equivFun.toLinearMap.comp
    ((R ℓ (a s)).comp b.equivFun.symm.toLinearMap))
  have act (s : Γ) (x : division X ℓ) :
      M s *ᵥ b.equivFun x = b.equivFun (R ℓ (a s) x) := by
    unfold M
    rw [LinearMap.toMatrix'_mulVec]
    change b.equivFun (R ℓ (a s) (b.equivFun.symm (b.equivFun x))) = _
    rw [b.equivFun.symm_apply_apply]
  constructor
  · intro h s
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := b.equivFun.surjective v
    change (A s).val *ᵥ b.equivFun x = M s *ᵥ b.equivFun x
    rw [act]
    exact h s x (R ℓ (a s) x) rfl
  · intro h s x y hxy
    have hs : (A s).val = M s := h s
    rw [hs, act]
    exact congrArg b.equivFun (show R ℓ (a s) x = y from Subtype.ext hxy)

theorem matrix_unique
    (ha : ∀ s (x y : division X ℓ), a s x = (y : X) →
      (A s).val *ᵥ b.equivFun x = b.equivFun y)
    (hb : ∀ s (x y : division X ℓ), a s x = (y : X) →
      (B s).val *ᵥ b.equivFun x = b.equivFun y) : A = B := by
  apply MonoidHom.ext
  intro s
  apply Units.ext
  exact ((matrix_iff a b A).mp ha s).trans ((matrix_iff a b B).mp hb s).symm

end Q473.MatrixUnique1923
