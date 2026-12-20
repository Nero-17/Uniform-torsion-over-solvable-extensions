import TowerVol24Extension

open Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

/- At a prime over a short finite ray the local equation of the
pulled-back ray is associated to z^s. The residual regular form,
written in the logarithmic frame, supplies the factor z^m. -/
theorem tower_vol24_fixed_lift {I J Up V Twist : Type}
    [AddCommGroup Up] [Module ℂ Up] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Twist] [Module ℂ Twist]
    (m : ℕ) (R : J → Type) [∀ j, CommRing (R j)] [∀ j, IsDomain (R j)]
    [∀ j, IsNoetherianRing (R j)] [∀ j, IsIntegrallyClosed (R j)]
    (residual : Up →ₗ[ℂ] V) (faithful : Function.Injective residual)
    (logCoeff : ∀ j, V → R j) (equation : ∀ j, R j)
    (nz : ∀ j, equation j ≠ 0)
    (sections : Submodule ℂ V)
    (frames : ∀ v, v ∈ sections ↔ ∀ j, equation j ∣ logCoeff j v)
    (localForm : ∀ j (P : Ideal (R j)) [P.IsPrime], P.height ≤ 1 →
      let loc := algebraMap (R j) (Localization.AtPrime P)
      IsUnit (loc (equation j)) ∨
        ∃ (z ray : Localization.AtPrime P) (s q : ℕ), s * q = m ∧
          Associated ray (z ^ s) ∧ Associated (loc (equation j)) (ray ^ q) ∧
          ∀ t, ∃ g : Localization.AtPrime P,
            loc (logCoeff j (residual t)) = z ^ m * g)
    (coordinates : ↥sections →ₗ[ℂ] (I → Twist))
    (hi : Function.Injective coordinates) :
    ∃ lift : Up →ₗ[ℂ] ↥sections, Function.Injective lift ∧
      (∀ t, (lift t).val = residual t) ∧ Function.Injective (coordinates.comp lift) := by
  have lands : ∀ t, residual t ∈ sections := by
    intro t
    apply (frames _).mpr
    intro j
    apply normal_dvd_of_localizations (equation j) (logCoeff j (residual t)) (nz j)
    intro P hp hP
    rcases localForm j P hP with h | ⟨z, ray, s, q, hsq, hr, he, hlog⟩
    · exact h.dvd
    · obtain ⟨g, hg⟩ := hlog t
      refine he.dvd.trans ((pow_dvd_pow_of_dvd hr.dvd q).trans ?_)
      rw [← pow_mul, hsq]
      exact ⟨g, hg⟩
  let lift := residual.codRestrict sections lands
  have hinj : Function.Injective lift := by
    intro a b h
    exact faithful (congrArg Subtype.val h)
  exact ⟨lift, hinj, fun _ => rfl, hi.comp hinj⟩

#print axioms tower_vol24_fixed_lift
end Q473Plus.Cad
