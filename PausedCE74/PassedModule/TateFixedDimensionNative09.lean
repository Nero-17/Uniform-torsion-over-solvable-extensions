import TorsionComponentsNative08

namespace Q473Plus.Lie.Grid.Model

theorem tate_fixed_dimension_native09 {A V : Type*} [AddCommGroup A]
    (σ : AddMonoid.End A) (T : ℕ → AddSubgroup A)
    (π : ∀ n, V → ↥(T n)) (surj : ∀ n, Function.Surjective (π n))
    (u : V → V) (proj : ∀ n x, (π n (u x)).val = σ (π n x).val)
    (fixed : ∀ x, u x = x)
    (B : AddSubgroup A)
    (C : AddSubgroup (σ - 1).ker)
    [Finite (↥(σ - 1).ker ⧸ C)]
    (inside : ∀ x : (σ - 1).ker, x ∈ C → x.val ∈ B)
    [∀ n, Fintype ↥(T n)] [∀ n, Fintype ↥(T n ⊓ B)]
    {g r : ℕ} (size : ∀ n, Fintype.card ↥(T n) = 3^(2*g*n))
    (small : ∀ n, Fintype.card ↥(T n ⊓ B) = 3^(2*r*n)) : g ≤ r := by
  classical
  letI := Fintype.ofFinite (↥(σ - 1).ker ⧸ C)
  have member (n : ℕ) (x : T n) : x.val ∈ (σ - 1).ker := by
    obtain ⟨v,rfl⟩ := surj n x
    change σ (π n v).val - (π n v).val = 0
    rw [← proj, fixed, sub_self]
  let lift : ∀ n, ↥(T n) → ↥(σ - 1).ker := fun n x => ⟨x.val, member n x⟩
  let q := QuotientAddGroup.mk' C
  refine torsion_components_native08 T B size small (fun n x => q (lift n x)) ?_
  intro n x y he
  have hz : q (lift n x - lift n y) = 0 := by
    rw [map_sub, he, sub_self]
  apply inside (lift n x - lift n y)
  exact (QuotientAddGroup.eq_zero_iff _).mp hz

end Q473Plus.Lie.Grid.Model
