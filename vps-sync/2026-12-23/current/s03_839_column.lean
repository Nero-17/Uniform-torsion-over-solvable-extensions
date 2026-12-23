import Mathlib

namespace Q473.CE74.Column839
noncomputable section
variable {p : ℕ} [Fact p.Prime] (D : PadicInt p) (k : ℕ)

abbrev O := QuadraticAlgebra (PadicInt p) D 0

def column : O D →+ ZMod (p ^ k) where
  toFun x := PadicInt.toZModPow k x.im
  map_zero' := by simp
  map_add' x y := by simp

def A : Submodule (PadicInt p) (O D) where
  carrier := (column D k).ker
  zero_mem' := (column D k).ker.zero_mem
  add_mem' := fun hx hy => (column D k).ker.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change PadicInt.toZModPow k x.im = 0 at hx
    change PadicInt.toZModPow k (c * x.im) = 0
    rw [map_mul, hx, mul_zero]

theorem mem_A (x : O D) : x ∈ A D k ↔ (p : PadicInt p) ^ k ∣ x.im := by
  change PadicInt.toZModPow k x.im = 0 ↔ _
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

theorem onto : Function.Surjective (column D k) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro y
  refine ⟨⟨0, (y.val : PadicInt p)⟩, ?_⟩
  change PadicInt.toZModPow k (y.val : PadicInt p) = y
  rw [map_natCast, ZMod.natCast_zmod_val]

def columnEquiv : (O D ⧸ A D k) ≃+ ZMod (p ^ k) :=
  QuotientAddGroup.quotientKerEquivOfSurjective (column D k) (onto D k)

theorem card_column : Nat.card (O D ⧸ A D k) = p ^ k := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_congr (columnEquiv D k).toEquiv, Nat.card_eq_fintype_card, ZMod.card]

end
end Q473.CE74.Column839
#print axioms Q473.CE74.Column839.card_column
