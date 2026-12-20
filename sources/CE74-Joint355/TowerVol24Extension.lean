import Q473Plus.Volume.AtlasCost
import Q473Plus.Volume.Codimension
import Q473Plus.Volume.MarkedCoefficient

open AlgebraicGeometry Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem tower_vol24_extension {ι J I : Type} {m : ℕ} (X : Resolution ι m)
    [∀ j, IsNoetherianRing (X.S j)] [∀ j, IsIntegrallyClosed (X.S j)]
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    (W : I → Z.Opens) [∀ i, Nonempty (W i)] [∀ i, Algebra ℂ Γ(Z, W i)]
    (hZ : ∀ i (c : ℂ), Z.germToFunctionField (W i)
      (algebraMap ℂ Γ(Z, W i) c) = algebraMap ℂ Z.functionField c)
    (w : I → Z.functionFieldˣ) (x : J → ∀ i, Γ(Z, W i))
    (pull : ↥(markedCoefficientSpace Z W hZ w m x) →ₗ[ℂ] X.M)
    {K : Type} [Field K] (incl : Z.functionField →+* K)
    (read : X.M → K) (unit : Kˣ)
    (compat : ∀ t, read (pull t) = (unit : K) * incl t.val)
    (hz : ∀ j, (X.C j).z (X.C j).a ≠ 0)
    (localTest : ∀ t j (P : Ideal (X.S j)) [P.IsPrime], P.height ≤ 1 →
      algebraMap (X.S j) (Localization.AtPrime P) ((X.C j).z (X.C j).a ^ m) ∣
        algebraMap (X.S j) (Localization.AtPrime P) (X.logChart j (pull t))) :
    ∃ extension : ↥(markedCoefficientSpace Z W hZ w m x) →ₗ[ℂ] X.regular,
      Function.Injective extension := by
  have regular : ∀ t, pull t ∈ X.regular := by
    intro t
    unfold Resolution.regular globalVanishing
    simp only [Submodule.mem_iInf]
    intro j
    exact normal_dvd_of_localizations ((X.C j).z (X.C j).a ^ m)
      (X.logChart j (pull t)) (pow_ne_zero _ (hz j)) (localTest t j)
  refine ⟨pull.codRestrict X.regular regular, ?_⟩
  intro t u h
  have he : pull t = pull u := congrArg Subtype.val h
  have hr := congrArg read he
  rw [compat, compat] at hr
  exact Subtype.ext (incl.injective (mul_left_cancel₀ unit.ne_zero hr))

#print axioms tower_vol24_extension
end Q473Plus.Cad
