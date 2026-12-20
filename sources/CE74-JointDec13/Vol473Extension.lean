import Vol473Ray
import TowerVol24Extension

open AlgebraicGeometry Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad
open scoped Classical

def vol473LocalOrder {R T : Type*} [CommRing R] (z : R) (f : T → R) (m : ℕ) : Prop :=
  IsUnit z ∨ ∃ (ε e s w : ℝ) (finite marked : Prop),
    0 < ε ∧ 1 ≤ e ∧ 0 < s ∧ 0 ≤ w ∧
    (ε * w < 1 → (if finite then e < s else ε * e * w < 1) → marked) ∧
    ∀ t, ∃ a : ℕ, z ^ a ∣ f t ∧
      (m : ℝ) * (ε * e * w + (if finite ∧ ε * w < 1 then e / s else 0) +
        (if marked then e else 0)) ≤ (a : ℝ)

theorem vol473_extension_of_orders {ι J I : Type} {m : ℕ} (X : Resolution ι m)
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
    (localTest : ∀ j (P : Ideal (X.S j)) [P.IsPrime], P.height ≤ 1 →
      vol473LocalOrder (algebraMap (X.S j) (Localization.AtPrime P) ((X.C j).z (X.C j).a))
        (fun t => algebraMap (X.S j) (Localization.AtPrime P) (X.logChart j (pull t))) m) :
    ∃ extension : ↥(markedCoefficientSpace Z W hZ w m x) →ₗ[ℂ] X.regular,
      Function.Injective extension := by
  refine tower_vol24_extension X Z W hZ w x pull incl read unit compat hz ?_
  intro t j P hp hP
  rw [map_pow]
  rcases localTest j P hP with h | ⟨ε,e,s,v,fin,marked,hε,he,hs,hv,hm,ha⟩
  · exact (h.pow m).dvd
  · exact CEVolume.rayLocalDivisibility _ _ m ε e s v fin marked hε he hs hv hm (.inr (ha t))
end Q473Plus.Cad

