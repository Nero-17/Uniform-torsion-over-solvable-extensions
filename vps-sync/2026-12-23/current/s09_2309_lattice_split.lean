import Mathlib

namespace Q473.LatticeSplit

variable {O L I : Type*} [CommRing O] [IsDomain O] [Field L]

theorem split (ι : O →+* L) (hi : Function.Injective ι)
    (w : I → O) (j : I) (hj : IsUnit (w j)) :
    (∀ x : I → O, (ι ∘ x) ∈ Submodule.span L ({ι ∘ w} : Set (I → L)) ↔
      x ∈ Submodule.span O ({w} : Set (I → O))) ∧
    ∃ P : (I → O) →ₗ[O] (I → O),
      LinearMap.range P = Submodule.span O ({w} : Set (I → O)) ∧
      P.comp P = P ∧
      (∀ x, x ∈ LinearMap.ker P ↔ x j = 0) ∧
      IsCompl (Submodule.span O ({w} : Set (I → O))) (LinearMap.ker P) := by
  obtain ⟨v, hv⟩ := hj.exists_left_inv
  let P : (I → O) →ₗ[O] (I → O) :=
    { toFun := fun x => (x j * v) • w
      map_add' := by intro x y; simp only [Pi.add_apply, add_mul, add_smul]
      map_smul' := by
        intro a x
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply, smul_smul] }
  have coord (x : I → O) : P x j = x j := by
    change x j * v * w j = x j
    rw [mul_assoc, hv, mul_one]
  have fixed (x : I → O) : P x = x ↔ x ∈ Submodule.span O ({w} : Set (I → O)) := by
    rw [Submodule.mem_span_singleton]
    constructor
    · exact fun h => ⟨x j * v, h⟩
    · rintro ⟨a, rfl⟩
      change (a * w j * v) • w = a • w
      rw [mul_assoc, mul_comm (w j), hv, mul_one]
  have idem (x : I → O) : P (P x) = P x :=
    (fixed _).mpr (Submodule.mem_span_singleton.mpr ⟨x j * v, rfl⟩)
  constructor
  · intro x
    rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      have ej : a * ι (w j) = ι (x j) := congrFun ha j
      have ea : ι (x j * v) = a := by
        rw [map_mul, ← ej, mul_assoc, ← map_mul, mul_comm (w j), hv, map_one, mul_one]
      refine ⟨x j * v, ?_⟩
      funext i
      apply hi
      change ι (x j * v * w i) = ι (x i)
      rw [map_mul, ea]
      exact congrFun ha i
    · rintro ⟨a, rfl⟩
      exact ⟨ι a, by funext i; exact (map_mul ι a (w i)).symm⟩
  refine ⟨P, ?_, LinearMap.ext idem, ?_, ?_⟩
  · ext x
    rw [← fixed x]
    constructor
    · rintro ⟨y, rfl⟩
      exact idem y
    · exact fun h => ⟨x, h⟩
  · intro x
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      rw [← coord x, h]
      rfl
    · intro h
      change (x j * v) • w = 0
      rw [h, zero_mul, zero_smul]
  · constructor
    · apply disjoint_iff.mpr
      apply le_antisymm _ bot_le
      intro x hx
      have he : x = 0 := ((fixed x).mpr hx.1).symm.trans (LinearMap.mem_ker.mp hx.2)
      rw [he]
      exact zero_mem _
    · apply codisjoint_iff.mpr
      apply top_unique
      intro x _
      exact Submodule.mem_sup.mpr ⟨P x, (fixed _).mp (idem x), x - P x,
        LinearMap.mem_ker.mpr (by rw [map_sub, idem, sub_self]), by abel⟩

end Q473.LatticeSplit
