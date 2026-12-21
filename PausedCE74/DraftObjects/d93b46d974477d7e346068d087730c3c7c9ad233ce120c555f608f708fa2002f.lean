import Q473VolumeDiscLocal
import Q473VolumeFibreQuotient
open Module Q473Plus.Volume Q473Plus.Volume.Cartier
open scoped Classical
namespace Q473Plus.Cad
theorem volume_disc_finite_fibre_drop {K : Type*} [Field K] {P C : Type} [Group P] [Fintype C]
    (t : P) (ε length : ℚ) (short : ε * length < 1)
    (ray : C → Ray) (e deg : C → ℕ)
    (hl : ∀ c, (ray c).length = length) (he : ∀ c, (ray c).e = e c)
    (hf : ∀ c, (ray c).finiteRay ↔ orderOf t ≠ 0)
    (ho : ∀ c, (ray c).finiteRay → (ray c).order = orderOf t)
    (marked : Finset C) (identify : ∀ c, c ∈ marked ↔ (ray c).marked ε)
    (R : ↥marked → Type*) [∀ c, CommRing (R c)] [∀ c, IsDomain (R c)]
    [∀ c, Algebra K (R c)] (z : ∀ c, R c) (hz : ∀ c, z c ≠ 0)
    (B : Type*) [CommRing B] [Algebra K B] [Module.Finite K B]
    (m : ↥marked → Ideal B)
    (quot : ∀ c : ↥marked, (B ⧸ m c) ≃ₐ[K]
      (R c ⧸ (Ideal.span {z c} : Ideal (R c))))
    (degree : ∀ c : ↥marked, finrank K (B ⧸ m c) = deg c.val)
    {F : Type*} [AddCommGroup F] [Module K F]
    (res : ∀ c : ↥marked, F →ₗ[K] (R c ⧸ (Ideal.span {z c} : Ideal (R c)) ^ e c.val))
    (extend : ∀ c : ↥marked, (R c ⧸ (Ideal.span {z c} : Ideal (R c)) ^ e c.val) →ₗ[K] F)
    (locality : ∀ x : F, (∀ c, res c x = 0) → x = 0)
    (same : ∀ c x, res c (extend c x) = x)
    (disjoint : ∀ c b, c ≠ b → ∀ x, res c (extend b x) = 0)
    (r : ℕ) (p q : Polynomial ℝ)
    (lower : (p - Polynomial.C (finrank K F : ℝ) * q).degree < (r : WithBot ℕ)) :
    finrank K F = (∑ c ∈ discMarked t ((ε * length : ℚ) : ℝ) e, e c * deg c) ∧
    (p - Polynomial.C
      ((∑ c ∈ discMarked t ((ε * length : ℚ) : ℝ) e, e c * deg c : ℕ) : ℝ) *
        q).degree < (r : WithBot ℕ) := by
  letI residueFinite : ∀ c : ↥marked,
      FiniteDimensional K (R c ⧸ (Ideal.span {z c} : Ideal (R c))) := by
    intro c
    let f := (quot c).toLinearEquiv.toLinearMap.comp ((m c).mkQ.restrictScalars K)
    exact Module.Finite.of_surjective f ((quot c).surjective.comp (m c).mkQ_surjective)
  letI powersFinite : ∀ c : ↥marked, ∀ j : ℕ,
      FiniteDimensional K (R c ⧸ (Ideal.span {z c} : Ideal (R c)) ^ j) :=
    fun c => volume_power_finite K (z c) (hz c)
  have localDegree (c : ↥marked) :
      finrank K (R c ⧸ (Ideal.span {z c} : Ideal (R c))) = deg c.val := by
    have h := volume_length_from_fibre_quotient K (z c) (hz c) (m c) (quot c) 1
    simpa only [pow_one, one_mul, degree c] using h
  exact volume_disc_local_drop t ε length short ray e deg hl he hf ho marked identify
    R z hz localDegree res extend locality same disjoint r p q lower

#print axioms volume_disc_finite_fibre_drop
end Q473Plus.Cad
