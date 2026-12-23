import Mathlib

namespace Q473.TateLift2368
variable (X : Type*) [AddCommGroup X]

def tower : AddSubgroup (ℕ → X) where
  carrier := {x | x 0 = 0 ∧ ∀ n : ℕ, (2 : ℕ) • x (n+1) = x n}
  zero_mem' := ⟨rfl, fun _ => smul_zero _⟩
  add_mem' := by
    rintro x y ⟨hx, sx⟩ ⟨hy, sy⟩
    exact ⟨by simp [hx, hy], fun n => by simp only [Pi.add_apply, smul_add, sx, sy]⟩
  neg_mem' := by
    rintro x ⟨hx, sx⟩
    exact ⟨by simp [hx], fun n => by simp only [Pi.neg_apply, smul_neg, sx]⟩

def torsion : AddSubgroup X where
  carrier := {x | (2 : ℕ) • x = 0}
  zero_mem' := smul_zero _
  add_mem' := by
    intro x y hx hy
    exact (smul_add (2 : ℕ) x y).trans ((congrArg₂ (· + ·) hx hy).trans (zero_add _))
  neg_mem' := by
    intro x hx
    exact (smul_neg (2 : ℕ) x).trans ((congrArg Neg.neg hx).trans neg_zero)

def first : tower X →+ torsion X where
  toFun x := ⟨x.val 1, (x.property.2 0).trans x.property.1⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable {X}

theorem first_surjective (h : Function.Surjective (fun x : X => (2 : ℕ) • x)) :
    Function.Surjective (first X) := by
  choose half hhalf using h
  intro P
  let y : ℕ → X := Nat.rec P.val (fun _ z => half z)
  let x : ℕ → X := fun n => Nat.casesOn n 0 y
  have hx : x ∈ tower X := by
    refine ⟨rfl, ?_⟩
    intro n
    cases n with
    | zero => exact P.property
    | succ m => exact hhalf (y m)
  exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩

def onTower (σ : X ≃+ X) (x : tower X) : tower X :=
  ⟨fun n => σ (x.val n), by
    refine ⟨(congrArg σ x.property.1).trans (map_zero σ), ?_⟩
    intro n
    exact (map_nsmul σ 2 (x.val (n+1))).symm.trans (congrArg σ (x.property.2 n))⟩

def onTorsion (σ : X ≃+ X) (P : torsion X) : torsion X :=
  ⟨σ P.val, (map_nsmul σ 2 P.val).symm.trans
    ((congrArg σ P.property).trans (map_zero σ))⟩

theorem first_equivariant (σ : X ≃+ X) (x : tower X) :
    first X (onTower σ x) = onTorsion σ (first X x) := by
  apply Subtype.ext
  rfl

end Q473.TateLift2368
