import FiniteZarhin53

namespace Q473Plus.Cad

variable {R V W G : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [Group G]
  (ρ : G →* (V ≃ₗ[R] V)) (σ : G →* (W ≃ₗ[R] W))

def zarhinEquiv473 (g : G) : (Fin 4 → V × W) ≃ₗ[R] (Fin 4 → V × W) where
  toFun := zarhinAct53 ρ σ g
  invFun x i := ((ρ g).symm (x i).1, (σ g).symm (x i).2)
  left_inv x := by
    funext i
    simp [zarhinAct53]
  right_inv x := by
    funext i
    simp [zarhinAct53]
  map_add' x y := by
    funext i
    simp [zarhinAct53]
  map_smul' a x := by
    funext i
    simp [zarhinAct53]

def zarhinRep473 : G →* ((Fin 4 → V × W) ≃ₗ[R] (Fin 4 → V × W)) where
  toFun := zarhinEquiv473 ρ σ
  map_one' := by
    apply LinearEquiv.ext
    intro x
    funext i
    change zarhinAct53 ρ σ 1 x i = x i
    simp [zarhinAct53]
  map_mul' g h := by
    apply LinearEquiv.ext
    intro x
    funext i
    change zarhinAct53 ρ σ (g * h) x i =
      zarhinAct53 ρ σ g (zarhinAct53 ρ σ h x) i
    simp only [zarhinAct53, map_mul]
    <;> rfl

theorem zarhinRep473_apply (g : G) (x : Fin 4 → V × W) :
    zarhinRep473 ρ σ g x = zarhinAct53 ρ σ g x := rfl

@[simp] theorem zarhinRep473_apply_coord (g : G) (x : Fin 4 → V × W) (i : Fin 4) :
    zarhinRep473 ρ σ g x i = (ρ g (x i).1, σ g (x i).2) := rfl

end Q473Plus.Cad
