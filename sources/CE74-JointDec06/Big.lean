import Mathlib

namespace Q473Plus.Cad

-- Sections in a common rational trivialization, indexed by the K and H coefficients.
theorem sectionPowerRank {k F : Type*} [Field k] [Field F] [Algebra k F]
    (S : ℤ → ℤ → Submodule k F)
    (unit : (1 : F) ∈ S 0 0)
    (mul : ∀ i j p q x y, x ∈ S i j → y ∈ S p q → x * y ∈ S (i+p) (j+q))
    (a : ℕ) {s : F} (hs : s ∈ S a (-1)) (hne : s ≠ 0)
    (m : ℕ) [FiniteDimensional k (S ((a : ℤ) * m) 0)] :
    Module.finrank k (S 0 m) ≤ Module.finrank k (S ((a : ℤ) * m) 0) := by
  have hp : ∀ n : ℕ, s ^ n ∈ S ((a : ℤ) * n) (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => simpa using unit
    | succ n ih =>
      simpa only [pow_succ, Nat.cast_succ, mul_add, mul_one, neg_add] using
        mul _ _ _ _ _ _ ih hs
  let f : S 0 m →ₗ[k] S ((a : ℤ) * m) 0 :=
    { toFun := fun x => ⟨s ^ m * x.val, by
        simpa using mul _ _ _ _ _ _ (hp m) x.property⟩
      map_add' := by intros; apply Subtype.ext; exact mul_add _ _ _
      map_smul' := by
        intro c x
        apply Subtype.ext
        change s ^ m * (c • x.val) = c • (s ^ m * x.val)
        rw [mul_smul_comm] }
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  intro x y h
  exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero m hne)
    (congrArg (fun z : S ((a : ℤ) * m) 0 => z.val) h))

end Q473Plus.Cad
