import TateSand69
import DiscValuation35

namespace Q473Plus.Lie
open Q473Plus.Effect.RankTables
variable {p : ℕ} [Fact p.Prime] {M N : Type*}
  [AddCommGroup M] [Module ℤ_[p] M] [AddCommGroup N] [Module ℤ_[p] N]

theorem tate_degree69 {d C : ℕ} (f : M →ₗ[ℤ_[p]] N) (g : N →ₗ[ℤ_[p]] M)
    (D : ℤ) (nz : D ≠ 0) (hC : D.natAbs ≤ C)
    (comp : ∀ y, f (g y) = (D : ℤ_[p]) • y)
    (b : M ≃ₗ[ℤ_[p]] (Fin d → ℤ_[p]))
    (hu : ¬ IsUnit (p : ℤ_[p])) (total : ∀ x y : ℤ_[p], x ∣ y ∨ y ∣ x) :
    (∀ y : N, (p : ℤ_[p])^(Nat.log p C) • y ∈ LinearMap.range f) ∧
    ∀ y : N, ∃ c : Fin d → ℤ_[p], f (b.symm c) = (p : ℤ_[p])^(Nat.log p C) • y := by
  obtain ⟨hd, ⟨u, fac⟩, _⟩ := disc_local_factor35 D nz hu total
  have hd' : p^(padicValNat p D.natAbs) ∣ D.natAbs := by
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  have hle := (Nat.le_of_dvd (Int.natAbs_pos.mpr nz) hd').trans hC
  have hc := (Int.natAbs_pos.mpr nz).trans_le hC
  have ha := (Nat.le_log_iff_pow_le (Fact.out : p.Prime).one_lt hc.ne').mpr hle
  obtain ⟨lower, coords⟩ := tate_sand69 f g (D : ℤ_[p]) comp b _ _ ha u fac
  refine ⟨lower, fun y => ?_⟩
  obtain ⟨c, he, _⟩ := coords y
  exact ⟨c, he⟩

end Q473Plus.Lie
