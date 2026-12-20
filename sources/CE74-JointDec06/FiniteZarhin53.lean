import Mathlib

namespace Q473Plus.Cad

variable (R V W : Type*) [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

def zarhinIn53 : V →ₗ[R] (Fin 4 → V × W) where
  toFun v i := if i = 0 then (v, 0) else 0
  map_add' v u := by
    funext i
    by_cases h : i = 0 <;> simp [h]
  map_smul' a v := by
    funext i
    by_cases h : i = 0 <;> simp [h]

def zarhinOut53 : (Fin 4 → V × W) →ₗ[R] V where
  toFun x := (x 0).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem zarhin_retract53 (v : V) :
    zarhinOut53 R V W (zarhinIn53 R V W v) = v := by
  simp [zarhinOut53, zarhinIn53]

theorem zarhin_comp53 :
    (zarhinOut53 R V W).comp (zarhinIn53 R V W) = LinearMap.id := by
  apply LinearMap.ext
  intro v
  exact zarhin_retract53 R V W v

theorem zarhin_injective53 : Function.Injective (zarhinIn53 R V W) :=
  Function.LeftInverse.injective (g := zarhinOut53 R V W) (zarhin_retract53 R V W)

variable {R V W} {G : Type*} [Group G]
  (ρ : G →* (V ≃ₗ[R] V)) (σ : G →* (W ≃ₗ[R] W))

def zarhinAct53 (g : G) (x : Fin 4 → V × W) (i : Fin 4) : V × W :=
  (ρ g (x i).1, σ g (x i).2)

theorem zarhin_in_equivariant53 (g : G) (v : V) :
    zarhinAct53 ρ σ g (zarhinIn53 R V W v) = zarhinIn53 R V W (ρ g v) := by
  funext i
  by_cases h : i = 0 <;> simp [zarhinAct53, zarhinIn53, h]

theorem zarhin_out_equivariant53 (g : G) (x : Fin 4 → V × W) :
    zarhinOut53 R V W (zarhinAct53 ρ σ g x) = ρ g (zarhinOut53 R V W x) :=
  rfl

end Q473Plus.Cad
