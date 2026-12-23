import Mathlib

namespace Q473.Torsion1623

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  (x : X →+ Y) (y : Y →+ X) {a D g : ℕ}

def kerEmbedding (hyx : ∀ u, y (x u) = a • u) :
    x.ker ↪ {u : X // a • u = 0} where
  toFun u := ⟨u.val, by
    have hu : x u.val = 0 := u.property
    rw [← hyx, hu, map_zero]⟩
  inj' := by
    intro u v h
    exact Subtype.ext (congrArg (fun z : {u : X // a • u = 0} => z.val) h)

theorem surjective_and_ker_bound
    (ha : 0 < a) (hD : a ≤ D)
    (hdiv : ∀ n : ℕ, 0 < n → ∀ v : Y, ∃ w : Y, n • w = v)
    (hxy : ∀ v, x (y v) = a • v)
    (hyx : ∀ u, y (x u) = a • u)
    (hcard : Nat.card {u : X // a • u = 0} = a ^ (2 * g)) :
    Function.Surjective x ∧ Finite x.ker ∧ Nat.card x.ker ≤ D ^ (2 * g) := by
  have ht : 0 < Nat.card {u : X // a • u = 0} := by
    rw [hcard]
    exact pow_pos ha _
  letI : Finite {u : X // a • u = 0} := Nat.finite_of_card_ne_zero ht.ne'
  let e := kerEmbedding x y hyx
  refine ⟨?_, Finite.of_injective e e.injective, ?_⟩
  · intro v
    obtain ⟨w, hw⟩ := hdiv a ha v
    exact ⟨y w, (hxy w).trans hw⟩
  · exact (Nat.card_le_card_of_injective e e.injective).trans
      (hcard.le.trans (Nat.pow_le_pow_left hD _))

end Q473.Torsion1623
