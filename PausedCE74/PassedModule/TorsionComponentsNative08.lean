import TorsionDimensionNative06

namespace Q473Plus.Lie.Grid.Model

theorem torsion_components_native08 {g r : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {A : Type*} [AddCommGroup A] (T : ℕ → AddSubgroup A) (B : AddSubgroup A)
    [∀ n, Fintype ↥(T n)] [∀ n, Fintype ↥(T n ⊓ B)]
    (size : ∀ n, Fintype.card ↥(T n) = 3^(2*g*n))
    (small : ∀ n, Fintype.card ↥(T n ⊓ B) = 3^(2*r*n))
    (component : ∀ n, ↥(T n) → C)
    (same : ∀ n (x y : ↥(T n)), component n x = component n y → x.val - y.val ∈ B) :
    g ≤ r := by
  classical
  refine torsion_dimension_native06 (fun n => ↥(T n)) size component ?_
  intro n c
  rw [← small n]
  by_cases h : Nonempty {x : ↥(T n) // component n x = c}
  · obtain ⟨a⟩ := h
    let f : {x : ↥(T n) // component n x = c} → ↥(T n ⊓ B) :=
      fun x => ⟨x.val.val - a.val.val, (T n).sub_mem x.val.property a.val.property,
        same n x.val a.val (x.property.trans a.property.symm)⟩
    apply Fintype.card_le_of_injective f
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    have hs : x.val.val - a.val.val = y.val.val - a.val.val := congrArg Subtype.val he
    simpa only [sub_add_cancel] using congrArg (fun z => z + a.val.val) hs
  · letI : IsEmpty {x : ↥(T n) // component n x = c} := ⟨fun x => h ⟨x⟩⟩
    simp

end Q473Plus.Lie.Grid.Model
