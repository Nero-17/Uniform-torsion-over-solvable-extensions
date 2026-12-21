import Mathlib

namespace Q473Plus.Cad

theorem localized_ray_mass_equiv {C D : Type*}
    (marked : Finset C) (localized : Finset D)
    (matchRay : ↥marked ≃ ↥localized)
    (e deg : C → ℕ) (localE localDeg : D → ℕ)
    (weight : ∀ c : ↥marked,
      e c.val * deg c.val = localE (matchRay c).val * localDeg (matchRay c).val) :
    (∑ c ∈ marked, e c * deg c) = ∑ d ∈ localized, localE d * localDeg d := by
  calc
    _ = ∑ c : ↥marked, e c.val * deg c.val :=
      (Finset.sum_attach marked (fun c => e c * deg c)).symm
    _ = ∑ d : ↥localized, localE d.val * localDeg d.val :=
      Fintype.sum_equiv matchRay _ _ weight
    _ = _ := Finset.sum_attach localized (fun d => localE d * localDeg d)

theorem localized_ray_mass_dedup {C D : Type*} [DecidableEq C] [DecidableEq D]
    (rays : List C) (localRays : List D)
    (matchRay : ↥(rays.toFinset) ≃ ↥(localRays.toFinset))
    (e deg : C → ℕ) (localE localDeg : D → ℕ)
    (ramification : ∀ c : ↥(rays.toFinset), e c.val = localE (matchRay c).val)
    (residue : ∀ c : ↥(rays.toFinset), deg c.val = localDeg (matchRay c).val) :
    (∑ c ∈ rays.toFinset, e c * deg c) =
      ∑ d ∈ localRays.toFinset, localE d * localDeg d := by
  apply localized_ray_mass_equiv rays.toFinset localRays.toFinset matchRay e deg localE localDeg
  intro c
  exact congrArg₂ Nat.mul (ramification c) (residue c)

end Q473Plus.Cad
