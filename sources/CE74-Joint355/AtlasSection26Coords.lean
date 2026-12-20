import AtlasSection25Coords
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query
variable {K F : Type} [Field K] [Field F] {p c r b : ℕ}
def coordProd26 (R : Fin p → Formula K (Fin p ⊕ Fin c)) : List (Fin p) → Formula K (Fin p ⊕ Fin c)
  | [] => .coeff 1
  | l :: s => .mul (R l) (coordProd26 R s)
def coordExcept26 (R : Fin p → Formula K (Fin p ⊕ Fin c)) (l : Fin p) : List (Fin p) → Formula K (Fin p ⊕ Fin c)
  | [] => .coeff 1
  | i :: s => if l = i then coordProd26 R s else .mul (R i) (coordExcept26 R l s)
theorem coordClear26 (ev : Formula K (Fin p ⊕ Fin c) → F)
    (one : ev (.coeff 1) = 1) (mul : ∀ u v, ev (.mul u v) = ev u * ev v)
    (R : Fin b → Formula K (Fin p ⊕ Fin c)) (t : Fin b → F) (k : Fin b)
    (rel : ∀ a, t a / t k = ev (R a))
    (α β : Fin r → Fin p → Fin b) (x : Fin r → Fin p → F)
    (hx : ∀ j l, x j l = t (α j l) / t (β j l))
    (nz : ∀ j l, ev (R (β j l)) ≠ 0) :
    let B := fun j => coordProd26 (fun l => R (β j l)) (List.finRange p)
    let A := fun j l => Formula.mul (R (α j l)) (coordExcept26 (fun u => R (β j u)) l (List.finRange p))
    (∀ j, ev (B j) ≠ 0) ∧ (∀ j l, x j l * ev (B j) = ev (A j l)) := by
  constructor
  · intro j
    suffices ∀ s : List (Fin p), ev (coordProd26 (fun l => R (β j l)) s) ≠ 0 from this _
    intro s
    induction s with
    | nil => rw [coordProd26, one]; exact one_ne_zero
    | cons l s ih => rw [coordProd26, mul]; exact mul_ne_zero (nz j l) ih
  · intro j l
    let U := fun u => R (β j u)
    have split (s : List (Fin p)) (h : l ∈ s) :
        ev (coordProd26 U s) = ev (U l) * ev (coordExcept26 U l s) := by
      induction s with
      | nil => simp at h
      | cons i s ih =>
        rw [coordProd26, mul, coordExcept26]
        by_cases e : l = i
        · rw [if_pos e, e]
        · rw [if_neg e, mul, ih ((List.mem_cons.mp h).resolve_left e), mul_left_comm]
    have val : x j l * ev (U l) = ev (R (α j l)) := by
      have nb : t (β j l) ≠ 0 := by
        intro h
        apply nz j l
        rw [← rel, h, zero_div]
      change x j l * ev (R (β j l)) = _
      rw [hx, ← rel, ← rel, ← mul_div_assoc, div_mul_cancel₀ _ nb]
    change x j l * ev (coordProd26 U (List.finRange p)) = ev (.mul (R (α j l)) (coordExcept26 U l (List.finRange p)))
    rw [split (List.finRange p) (by simp), ← mul_assoc, val, mul]
#print axioms coordClear26
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
