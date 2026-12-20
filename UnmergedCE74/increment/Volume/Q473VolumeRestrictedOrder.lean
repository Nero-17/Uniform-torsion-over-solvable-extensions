import Q473VolumeRestrict
import Q473VolumeMarkedCoordinate
open AlgebraicGeometry Q473Plus.Volume Q473Plus.Volume.Cartier
namespace Q473Plus.Cad

theorem volume_restricted_coordinate_order
    (Z : Scheme.{0}) [AlgebraicGeometry.IsIntegral Z] [Algebra ℂ Z.functionField]
    {I J : Type} [Finite I] [Fintype J]
    (U : I → Z.Opens) [∀ j, Nonempty (U j)] [∀ j, Algebra ℂ Γ(Z, U j)]
    (hZ : ∀ j (c : ℂ), Z.germToFunctionField (U j)
      (algebraMap ℂ Γ(Z, U j) c) = algebraMap ℂ Z.functionField c)
    (w : I → Z.functionFieldˣ) (m : ℕ) (x : J → ∀ j, Γ(Z, U j))
    {A : Type} [AddCommGroup A] [Module ℂ A]
    (generic : A →ₗ[ℂ] Z.functionField) (chart : ∀ j, A →ₗ[ℂ] Γ(Z, U j))
    (matching : ∀ t j, genericSection Z U w j (hZ j) (chart j t) = generic t)
    (t : A) (ht : generic t ∈ markedCoefficientSpace Z U hZ w m x)
    {R : Type*} [CommRing R] (j : I) (φ : Γ(Z, U j) →+* R)
    (z : R) (e : ℕ) {N : ℕ} (coord : Fin N → R) (v : Fin N → ℕ)
    (orders : ∀ q, z ^ (e * v q) ∣ coord q)
    (marked : ∃ i, ∃ q : Fin N, 0 < v q ∧ coord q ∣ φ (x i j)) :
    z ^ (e * m) ∣ φ (chart j t) := by
  have hk : t ∈ LinearMap.ker ((markedCoefficientSpace Z U hZ w m x).mkQ.comp generic) := by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact ht
  rw [volume_restriction_same_kernel Z U hZ w m x generic chart matching,
    LinearMap.mem_ker] at hk
  obtain ⟨i, q, hq, hdiv⟩ := marked
  have hm : chart j t ∈ ((Ideal.span ({x i j ^ m} : Set Γ(Z, U j))).restrictScalars ℂ) :=
    (Submodule.Quotient.mk_eq_zero _).mp (congrFun (congrFun hk i) j)
  have hd : x i j ^ m ∣ chart j t := Ideal.mem_span_singleton.mp hm
  have hle : e ≤ e * v q := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left e (show 1 ≤ v q from hq)
  have hz : z ^ e ∣ φ (x i j) := dvd_trans (pow_dvd_pow z hle) (dvd_trans (orders q) hdiv)
  have hmap := map_dvd φ hd
  rw [map_pow] at hmap
  rw [pow_mul]
  exact dvd_trans (pow_dvd_pow_of_dvd hz m) hmap

end Q473Plus.Cad
