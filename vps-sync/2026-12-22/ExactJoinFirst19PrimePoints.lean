import ExactJoinFirst19Huryn
import ExactJoinFirst19Stability
import ExactJoinFirst19Elliptic

namespace Q473Plus
open Q473.Main Q473.Variety Q473.Fields Q473.DepthBridge Q473.Division Q473.ModelBridge
open Q473.CountBridge Q473.Height Exact Q473.PrimeBridge

theorem support_from_prime_points {g d : ℕ} (i : Member g d)
    (points : Set.Finite {x : SolTorsion i.variety | (addOrderOf x).Prime}) :
    Set.Finite {p : ℕ | p.Prime ∧ ∃ x : SolTorsion i.variety, p ∣ addOrderOf x} := by
  apply (points.image (fun x => addOrderOf x)).subset
  rintro p ⟨hp,x,k,hk⟩
  have pos : 0 < addOrderOf x := by
    obtain ⟨n, hn, he⟩ := x.property.2
    exact Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero
      (show n • x = 0 from Subtype.ext he)) hn
  have killed : p • (k • x) = 0 := by
    rw [← mul_smul, ← hk, addOrderOf_nsmul_eq_zero]
  have nz : k • x ≠ 0 := by
    intro eq
    have kp : 0 < k := Nat.pos_of_ne_zero (by intro h; simp [hk,h] at pos)
    have small := Nat.le_of_dvd kp (addOrderOf_dvd_of_nsmul_eq_zero eq)
    rw [hk] at small
    exact (Nat.not_lt_of_ge small) (by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt kp)
  have ord : addOrderOf (k • x) = p := by
    rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero killed) with h | h
    · exact False.elim (nz (by simpa [h] using addOrderOf_nsmul_eq_zero (k • x)))
    · exact h
  exact ⟨k • x, show (addOrderOf (k • x)).Prime from ord.symm ▸ hp, ord⟩

theorem common_from_prime_points {g d : ℕ} (analytic : GeometricUniformisation)
    (i : Member g d) (faltings : TateSemisimplicity)
    (refs : ∀ p : ℕ, ∀ [Fact p.Prime], FreeLieReferences p)
    (fin : ∀ h, Finite (torsionOver i.variety (solvableLayer i.K h)))
    (points : Set.Finite {x : SolTorsion i.variety | (addOrderOf x).Prime}) :
    CommonLaw analytic i ∧
    LogLaw (fun h => Real.log (Nat.card (i.variety.fieldTorsion (solvableLayer i.K h)))) :=
  fixed_laws_from_huryn analytic i faltings refs fin (support_from_prime_points i points)

end Q473Plus
