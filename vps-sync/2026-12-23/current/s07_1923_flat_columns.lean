import Q473.Main.Fixed
import Q473.Rank.Restriction

namespace Q473.FlatColumns1923
open Q473.Main Q473.Rank Matrix

def C (ℓ r g : ℕ) [Fact ℓ.Prime] :
    (Fin r × Fin (2*g) → ZMod ℓ) ≃ₗ[ZMod ℓ] (Fin r → Fin (2*g) → ZMod ℓ) where
  toFun x i j := x (i,j)
  invFun y p := y p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {X : Type*} [AddCommGroup X] {ℓ r g : ℕ}
  [Fact ℓ.Prime] [Module (ZMod ℓ) (division X ℓ)]

def R (ℓ : ℕ) [Fact ℓ.Prime] [Module (ZMod ℓ) (division X ℓ)]
    (σ : X ≃+ X) : Module.End (ZMod ℓ) (division X ℓ) :=
  let f : division X ℓ →+ division X ℓ :=
    { toFun := fun x => ⟨σ x, by
        change ℓ • σ (x : X) = 0
        rw [← map_nsmul, show ℓ • (x : X) = 0 from x.property, map_zero]⟩
      map_zero' := Subtype.ext (map_zero σ)
      map_add' := fun x y => Subtype.ext (map_add σ (x : X) (y : X)) }
  f.toZModLinearMap ℓ

variable (b : Module.Basis (Fin (2*g)) (ZMod ℓ) (division X ℓ)) (σ : X ≃+ X)

noncomputable def M :=
  LinearMap.toMatrix' (b.equivFun.toLinearMap.comp
    ((R ℓ σ).comp b.equivFun.symm.toLinearMap))

noncomputable def columns (y : Fin r → Fin (2*g) → ZMod ℓ) :=
  fun i => b.equivFun (R ℓ σ (b.equivFun.symm (y i)))

theorem intertwine (x : Fin r × Fin (2*g) → ZMod ℓ) (i : Fin r) :
    C ℓ r g (diagonalBlocks (M b σ) x) i =
      b.equivFun (R ℓ σ (b.equivFun.symm (C ℓ r g x i))) := by
  change M b σ *ᵥ (C ℓ r g x i) = _
  unfold M
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem transport (U : Submodule (ZMod ℓ) (Fin r × Fin (2*g) → ZMod ℓ)) :
    ((∀ x ∈ U, diagonalBlocks (M b σ) x ∈ U) ↔
      ∀ y ∈ U.map (C ℓ r g).toLinearMap,
        columns b σ y ∈ U.map (C ℓ r g).toLinearMap) ∧
    (U.map (C ℓ r g).toLinearMap ≠ ⊥ ↔ U ≠ ⊥) := by
  have eq (x : Fin r × Fin (2*g) → ZMod ℓ) :
      C ℓ r g (diagonalBlocks (M b σ) x) = columns b σ (C ℓ r g x) :=
    funext (intertwine b σ x)
  constructor
  · constructor
    · rintro h _ ⟨x,hx,rfl⟩
      exact ⟨_, h x hx, eq x⟩
    · intro h x hx
      obtain ⟨z,hz,he⟩ := h (C ℓ r g x) ⟨x,hx,rfl⟩
      have hzx : z = diagonalBlocks (M b σ) x :=
        (C ℓ r g).injective (he.trans (eq x).symm)
      exact hzx ▸ hz
  · constructor
    · intro h hu
      apply h
      rw [hu, Submodule.map_bot]
    · intro h hu
      apply h
      apply le_bot_iff.mp
      intro x hx
      have mem : C ℓ r g x ∈ U.map (C ℓ r g).toLinearMap := ⟨x,hx,rfl⟩
      rw [hu] at mem
      have z : C ℓ r g x = 0 := by simpa using mem
      have hx0 := (C ℓ r g).injective (z.trans (map_zero (C ℓ r g)).symm)
      rw [hx0]
      exact Submodule.zero_mem _

end Q473.FlatColumns1923
