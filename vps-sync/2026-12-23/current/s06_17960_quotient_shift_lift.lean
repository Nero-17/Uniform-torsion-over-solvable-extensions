import s06_17931_quotlift
import s06_17931_tatemap
import s06_17960_tate_cancel

namespace Q473.QuotientShift17960
open Q473Plus.Tate17931 Q473.QuotLift17931

variable {X : Type*} [AddCommGroup X] (W : AddSubgroup X) (ℓ n : ℕ)

def lattice : AddSubgroup (compatible ℓ X) :=
  W.comap (project ℓ n)

def shift : lattice W ℓ n →+ compatible ℓ (X ⧸ W) where
  toFun x := ⟨fun k => QuotientAddGroup.mk' W (x.val.val (k + n)), by
    constructor
    · change QuotientAddGroup.mk' W (x.val.val (0 + n)) = 0
      rw [zero_add]
      exact (QuotientAddGroup.eq_zero_iff _).mpr
        (show x.val.val n ∈ W from x.property)
    · intro k
      change ℓ • QuotientAddGroup.mk' W (x.val.val (k + 1 + n)) =
        QuotientAddGroup.mk' W (x.val.val (k + n))
      rw [← map_nsmul, show k + 1 + n = k + n + 1 by omega,
        x.val.property.2 (k + n)]⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero (QuotientAddGroup.mk' W))
  map_add' x y := Subtype.ext (funext fun k =>
    map_add (QuotientAddGroup.mk' W) (x.val.val (k + n)) (y.val.val (k + n)))

variable (kill : ∀ w ∈ W, ℓ ^ n • w = (0 : X))

theorem lands (z : compatible ℓ (X ⧸ W)) :
    T ℓ (back W ℓ n kill) z ∈ lattice W ℓ n := by
  change back W ℓ n kill (z.val n) ∈ W
  apply (QuotientAddGroup.eq_zero_iff _).mp
  exact ((quotient_data W ℓ n kill).2.2.2.1 (z.val n)).trans (torsion ℓ z n)

def down : compatible ℓ (X ⧸ W) →+ lattice W ℓ n :=
  (T ℓ (back W ℓ n kill)).codRestrict (lattice W ℓ n) (lands W ℓ n kill)

theorem descend_coord {G : Type*} [AddCommGroup G] (x : compatible ℓ G) (k : ℕ) :
    ℓ ^ n • x.val (k + n) = x.val k :=
  Q473.Tate17960.descend (G := G) (ℓ := ℓ) ⟨x.val,x.property⟩ k n

theorem down_shift (x : lattice W ℓ n) :
    down W ℓ n kill (shift W ℓ n x) = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext k
  exact ((quotient_data W ℓ n kill).2.2.1 (x.val.val (k + n))).trans
    (descend_coord ℓ n x.val k)

theorem shift_down (z : compatible ℓ (X ⧸ W)) :
    shift W ℓ n (down W ℓ n kill z) = z := by
  apply Subtype.ext
  funext k
  exact ((quotient_data W ℓ n kill).2.2.2.1 (z.val (k + n))).trans
    (descend_coord ℓ n z k)

def shiftEquiv : lattice W ℓ n ≃+ compatible ℓ (X ⧸ W) where
  toFun := shift W ℓ n
  invFun := down W ℓ n kill
  left_inv := down_shift W ℓ n kill
  right_inv := shift_down W ℓ n kill
  map_add' := map_add (shift W ℓ n)

#print axioms shiftEquiv
end Q473.QuotientShift17960
