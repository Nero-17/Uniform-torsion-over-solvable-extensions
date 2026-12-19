import Mathlib

/-! Integral coordinates for four copies of a finite level module. -/

namespace Q473.PolarBridge.LevelReduction

noncomputable section

abbrev M (N : ℕ) :=
  ((Fin N → ℤ) × (Fin N → ℤ)) × ((Fin N → ℤ) × (Fin N → ℤ))

private def splitCoordinates (I : Type) :
    ((I ⊕ I) → ℤ) ≃+ ((I → ℤ) × (I → ℤ)) where
  toFun f := (fun i => f (.inl i), fun i => f (.inr i))
  invFun x := Sum.elim x.1 x.2
  left_inv f := by funext i; cases i <;> rfl
  right_inv x := rfl
  map_add' _ _ := rfl

/-- The integral homology of the fourth power, in two pairs of columns. -/
def basis (N : ℕ) : M N ≃+ (Fin (4 * N) → ℤ) := by
  let e : ((Fin N ⊕ Fin N) ⊕ (Fin N ⊕ Fin N)) ≃ Fin (4 * N) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  let combine := (splitCoordinates (Fin N)).symm
  refine ((combine.prodCongr combine).trans
    (splitCoordinates (Fin N ⊕ Fin N)).symm).trans ?_
  exact
    { toFun := fun f i => f (e.symm i)
      invFun := fun f i => f (e i)
      left_inv := fun f => funext fun i => congrArg f (e.symm_apply_apply i)
      right_inv := fun f => funext fun i => congrArg f (e.apply_symm_apply i)
      map_add' := fun _ _ => rfl }

variable {u N : ℕ} {T : Type} [AddCommGroup T] [Module (ZMod (3 ^ u)) T]
    (b : Module.Basis (Fin N) (ZMod (3 ^ u)) T)

def redOne : (Fin N → ℤ) →+ T where
  toFun x := b.equivFun.symm (fun i => (x i : ZMod (3 ^ u)))
  map_zero' := by simp
  map_add' x y := by
    rw [← map_add]
    apply congrArg b.equivFun.symm
    funext i
    simp

theorem kerOne (y : Fin N → ℤ) (h : redOne (u := u) b y = 0) :
    ∃ z : Fin N → ℤ, y = (3 : ℕ) ^ u • z := by
  have hzero : (fun i => (y i : ZMod (3 ^ u))) = 0 := by
    apply b.equivFun.symm.injective
    rw [map_zero]
    exact h
  have hd (i : Fin N) : ((3 ^ u : ℕ) : ℤ) ∣ y i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (y i) (3 ^ u)).mp (congrFun hzero i)
  choose z hz using hd
  refine ⟨z, ?_⟩
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul]
  exact hz i

def red : M N →+ ((T × T) × (T × T)) :=
  let one := redOne (u := u) b
  (one.prodMap one).prodMap (one.prodMap one)

theorem ker (y : M N) (h : red (u := u) b y = 0) :
    ∃ z : M N, y = (3 : ℕ) ^ u • z := by
  obtain ⟨z₁, h₁⟩ := kerOne (u := u) b y.1.1 (congrArg (fun x => x.1.1) h)
  obtain ⟨z₂, h₂⟩ := kerOne (u := u) b y.1.2 (congrArg (fun x => x.1.2) h)
  obtain ⟨z₃, h₃⟩ := kerOne (u := u) b y.2.1 (congrArg (fun x => x.2.1) h)
  obtain ⟨z₄, h₄⟩ := kerOne (u := u) b y.2.2 (congrArg (fun x => x.2.2) h)
  exact ⟨((z₁, z₂), (z₃, z₄)), Prod.ext (Prod.ext h₁ h₂) (Prod.ext h₃ h₄)⟩

end

end Q473.PolarBridge.LevelReduction
