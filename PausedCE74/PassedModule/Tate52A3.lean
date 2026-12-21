import TateGeo135

namespace Q473Plus.Effect.RankTables
open Q473.Variety Q473.PrimeBridge Q473.Main Q473.ModelBridge Q473.DepthBridge

variable {K L : Type} [Field K] [Field L] {A B : AbelianVariety K}

theorem dual_eval52A3 {p : ℕ}
    (f : ↥(division A.Points 3) →+ ↥(division B.Points 3))
    (g : ↥(division B.Points 3) →+ ↥(division A.Points 3))
    (gf : ∀ x, g (f x) = p • x)
    (χ : ↥(division A.Points 3) →+ Additive (rootsOfUnity 3 L))
    (x : division A.Points 3) :
    ((χ.comp g) (f x)).toMul = (χ x).toMul ^ p := by
  rw [AddMonoidHom.comp_apply, gf, map_nsmul]
  clear gf
  induction p with
  | zero => rw [zero_smul, pow_zero]; rfl
  | succ n ih =>
    rw [succ_nsmul, pow_succ]
    exact congrArg (fun z => z * (χ x).toMul) ih

theorem dual_cancel52A3 {p : ℕ} (hp : Nat.Coprime p 3)
    (f : ↥(division A.Points 3) →+ ↥(division B.Points 3))
    (g : ↥(division B.Points 3) →+ ↥(division A.Points 3))
    (gf : ∀ x, g (f x) = p • x)
    (χ ψ : ↥(division A.Points 3) →+ Additive (rootsOfUnity 3 L))
    (h : ∀ x, (χ.comp g) (f x) = (ψ.comp g) (f x)) : χ = ψ := by
  obtain ⟨k, t, ht⟩ := inverse135 (by decide : 1 < (3 : ℕ)) hp
  apply AddMonoidHom.ext
  intro x
  have recover : k • g (f x) = x := by
    have hx : (3 : ℕ) • x = 0 := Subtype.ext x.property
    rw [gf, ← mul_smul, ht, add_smul, one_smul, mul_smul, hx, smul_zero, add_zero]
  calc
    χ x = χ (k • g (f x)) := congrArg χ recover.symm
    _ = ψ (k • g (f x)) := by
      rw [map_nsmul, map_nsmul]
      exact congrArg (fun z => k • z) (h x)
    _ = ψ x := congrArg ψ recover

end Q473Plus.Effect.RankTables
