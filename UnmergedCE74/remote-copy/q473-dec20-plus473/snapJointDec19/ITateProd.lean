import Mathlib

namespace Q473.ITateProd

variable (R : Type*) [CommRing R] (p : ℕ)
variable (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Compatible points, with level zero included. -/
def tower : Submodule R (ℕ → M) where
  carrier := {x | x 0 = 0 ∧ ∀ n : ℕ, p • x (n+1) = x n}
  zero_mem' := ⟨rfl, fun _ => nsmul_zero _⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨by change x 0 + y 0 = 0; rw [hx.1, hy.1, zero_add],
      fun n => (smul_add p (x (n+1)) (y (n+1))).trans
        (congrArg₂ (· + ·) (hx.2 n) (hy.2 n))⟩
  smul_mem' := by
    intro c x hx
    exact ⟨by change c • x 0 = 0; rw [hx.1, smul_zero],
      fun n => (smul_comm p c (x (n+1))).trans (congrArg (c • ·) (hx.2 n))⟩

def zarhinEquiv : tower R p (Fin 4 → M × N) ≃ₗ[R]
    (Fin 4 → tower R p M × tower R p N) where
  toFun x i :=
    (⟨fun n => (x.val n i).1, congrArg (fun f : Fin 4 → M × N => (f i).1) x.property.1,
      fun n => congrArg (fun f : Fin 4 → M × N => (f i).1) (x.property.2 n)⟩,
     ⟨fun n => (x.val n i).2, congrArg (fun f : Fin 4 → M × N => (f i).2) x.property.1,
      fun n => congrArg (fun f : Fin 4 → M × N => (f i).2) (x.property.2 n)⟩)
  invFun y := ⟨fun n i => ((y i).1.val n, (y i).2.val n),
    funext fun i => Prod.ext (y i).1.property.1 (y i).2.property.1,
    fun n => funext fun i => Prod.ext ((y i).1.property.2 n) ((y i).2.property.2 n)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An additive point map acts on every level. -/
def onTower {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (f : A →+ B) (x : tower R p A) : tower R p B :=
  ⟨fun n => f (x.val n), (congrArg f x.property.1).trans (map_zero f),
    fun n => (map_nsmul f p (x.val (n+1))).symm.trans (congrArg f (x.property.2 n))⟩

def diagonal (f : M →+ M) (g : N →+ N) : (Fin 4 → M × N) →+ (Fin 4 → M × N) where
  toFun x i := (f (x i).1, g (x i).2)
  map_zero' := funext fun _ => Prod.ext (map_zero f) (map_zero g)
  map_add' x y := funext fun i =>
    Prod.ext (map_add f (x i).1 (y i).1) (map_add g (x i).2 (y i).2)

theorem zarhinEquiv_equivariant (f : M →+ M) (g : N →+ N)
    (x : tower R p (Fin 4 → M × N)) (i : Fin 4) :
    zarhinEquiv R p M N (onTower R p (diagonal M N f g) x) i =
      (onTower R p f (zarhinEquiv R p M N x i).1,
       onTower R p g (zarhinEquiv R p M N x i).2) := rfl

end Q473.ITateProd
