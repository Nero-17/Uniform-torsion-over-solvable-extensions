import Mathlib

namespace Q473Plus.Primary2353
variable (H : Type*) [AddCommGroup H] (ℓ : ℕ)

def primary : AddSubgroup H where
  carrier := {x | ∃ n : ℕ, ℓ ^ n • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [smul_add, pow_add, mul_smul (ℓ ^ n) (ℓ ^ m) y, hm, smul_zero, add_zero]
    rw [mul_comm, mul_smul, hn, smul_zero]
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [smul_neg, hn, neg_zero]⟩

variable {H} {A : Type*} [AddCommGroup A] (i : H →+ A)

theorem forward {x : H} (hx : x ∈ primary H ℓ) : i x ∈ primary A ℓ := by
  obtain ⟨n, hn⟩ := hx
  exact ⟨n, by rw [← map_nsmul, hn, map_zero]⟩

theorem pull (hi : Function.Injective i) :
    primary H ℓ = (primary A ℓ).comap i := by
  ext x
  change x ∈ primary H ℓ ↔ i x ∈ primary A ℓ
  refine ⟨forward ℓ i, ?_⟩
  rintro ⟨n, hn⟩
  exact ⟨n, hi (by rw [map_nsmul, hn, map_zero])⟩

theorem image_eq (hi : Function.Injective i) :
    (primary H ℓ).map i = i.range ⊓ primary A ℓ := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, forward ℓ i hx⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨x, by rw [pull ℓ i hi]; exact hx, rfl⟩

def restrictPrimary : primary H ℓ →+ primary A ℓ where
  toFun x := ⟨i x.val, forward ℓ i x.property⟩
  map_zero' := Subtype.ext (map_zero i)
  map_add' x y := Subtype.ext (map_add i x.val y.val)

theorem restrict_val (x : primary H ℓ) :
    (restrictPrimary ℓ i x).val = i x.val := rfl

theorem restrict_injective (hi : Function.Injective i) :
    Function.Injective (restrictPrimary ℓ i) := by
  intro x y h
  exact Subtype.ext (hi (congrArg Subtype.val h))

end Q473Plus.Primary2353
