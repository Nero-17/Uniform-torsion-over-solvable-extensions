import s09_2368_tate_lift
import s06_17961_shift_kernel

namespace Q473.TateLift2368

variable (X : Type*) [AddCommGroup X]

def twice : tower X →+ tower X where
  toFun x := (2 : ℕ) • x
  map_zero' := smul_zero _
  map_add' x y := smul_add _ x y

theorem twice_range : (twice X).range = (first X).ker := by
  ext x
  change (∃ y : tower X, (2 : ℕ) • y = x) ↔ first X x = 0
  have hs := Q473.S06.ShiftKernel.shift_kernel (G := X) (ℓ := 2) x 1
  rw [pow_one] at hs
  constructor
  · intro h
    exact Subtype.ext (hs.mpr h)
  · intro h
    exact hs.mp (congrArg (fun y : torsion X => y.val) h)

abbrev ModTwo := (tower X) ⧸ (twice X).range

variable {X}

noncomputable def firstEquiv (h : Function.Surjective (fun x : X => (2 : ℕ) • x)) :
    ModTwo X ≃+ torsion X :=
  (QuotientAddGroup.quotientAddEquivOfEq (twice_range X)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (first X) (first_surjective h))

theorem firstEquiv_mk (h : Function.Surjective (fun x : X => (2 : ℕ) • x))
    (x : tower X) : firstEquiv h (QuotientAddGroup.mk x) = first X x := by
  unfold firstEquiv
  rw [AddEquiv.trans_apply, QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

def towerMap (σ : X ≃+ X) : tower X →+ tower X where
  toFun := onTower σ
  map_zero' := by
    apply Subtype.ext
    funext n
    exact map_zero σ
  map_add' x y := by
    apply Subtype.ext
    funext n
    exact map_add σ (x.val n) (y.val n)

def quotientMap (σ : X ≃+ X) : ModTwo X →+ ModTwo X :=
  QuotientAddGroup.map (twice X).range (twice X).range (towerMap σ) (by
    rintro x ⟨y, rfl⟩
    exact ⟨towerMap σ y, (map_nsmul (towerMap σ) 2 y).symm⟩)

theorem quotientMap_mk (σ : X ≃+ X) (x : tower X) :
    quotientMap σ (QuotientAddGroup.mk x) = QuotientAddGroup.mk (onTower σ x) := rfl

theorem quotientMap_left (σ : X ≃+ X) (q : ModTwo X) :
    quotientMap σ.symm (quotientMap σ q) = q := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [quotientMap_mk, quotientMap_mk]
  have he : onTower σ.symm (onTower σ x) = x := by
    apply Subtype.ext
    funext n
    exact σ.symm_apply_apply (x.val n)
  rw [he]

def quotientAction (σ : X ≃+ X) : ModTwo X ≃+ ModTwo X where
  toFun := quotientMap σ
  invFun := quotientMap σ.symm
  left_inv := quotientMap_left σ
  right_inv := quotientMap_left σ.symm
  map_add' := map_add (quotientMap σ)

theorem firstEquiv_equivariant (h : Function.Surjective (fun x : X => (2 : ℕ) • x))
    (σ : X ≃+ X) (q : ModTwo X) :
    firstEquiv h (quotientAction σ q) = onTorsion σ (firstEquiv h q) := by
  change firstEquiv h (quotientMap σ q) = _
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [quotientMap_mk, firstEquiv_mk, firstEquiv_mk, first_equivariant]

end Q473.TateLift2368
