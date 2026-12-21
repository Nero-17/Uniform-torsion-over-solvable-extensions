import TateGeo87
import TateGeo91

namespace Q473Plus.Cad.LevelThree
open Q473Plus.Effect.RankTables

theorem compatibleGenerators104 {L : Type} [Field L] [IsAlgClosed L]
    {p : ℕ} [Fact p.Prime] (z : L) (hz : z ^ p = 1) (hne : z ≠ 1) :
    ∃ u : (n : ℕ) → ↥(rootsOfUnity (p ^ (n+1)) L),
      ((u 0).val : L) = z ∧
      (∀ n, IsPrimitiveRoot ((u n).val : L) (p ^ (n+1))) ∧
      ∀ n, rootDown91 p (n+1) (Additive.ofMul (u (n+1))) = Additive.ofMul (u n) := by
  obtain ⟨ζ, h0, step, _, prim⟩ := geo87Chain z hz hne
  have nz (n : ℕ) : ζ n ≠ 0 := by
    intro h
    have e := (prim n).pow_eq_one
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at e
    exact zero_ne_one e
  let u (n : ℕ) : ↥(rootsOfUnity (p ^ (n+1)) L) :=
    ⟨Units.mk0 (ζ n) (nz n), by
      change (Units.mk0 (ζ n) (nz n)) ^ (p ^ (n+1)) = 1
      apply Units.ext
      rw [Units.val_pow]
      exact (prim n).pow_eq_one⟩
  refine ⟨u, h0, prim, ?_⟩
  intro n
  change Additive.ofMul (downHom86 L p (n+1) (u (n+1))) = Additive.ofMul (u n)
  apply congrArg Additive.ofMul
  apply Subtype.ext
  change (u (n+1)).val ^ p = (u n).val
  apply Units.ext
  rw [Units.val_pow]
  exact step n

end Q473Plus.Cad.LevelThree
