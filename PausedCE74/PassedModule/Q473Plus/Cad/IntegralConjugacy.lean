import Q473Plus.Cad.LevelConjugacy
namespace Q473Plus.Cad
open Matrix Set
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
local notation "U" => GeneralLinearGroup I ℤ_[p]

theorem lift_finite_matrix {n : ℕ} (hn : 0 < n) (b : GeneralLinearGroup I (ZMod (p^n))) :
    ∃ a : U, GeneralLinearGroup.map (PadicInt.toZModPow n) a = b := by
  let M : Matrix I I ℤ_[p] := Matrix.of fun i j => ((b.val i j).val : ℤ_[p])
  let q := PadicInt.toZModPow (p := p) n
  have eq : q.mapMatrix M = b.val := by
    ext i j
    change q ((b.val i j).val : ℤ_[p]) = _
    rw [map_natCast,ZMod.natCast_zmod_val]
  have unit : IsUnit (q M.det) := by
    rw [RingHom.map_det,eq]
    exact (Matrix.isUnit_iff_isUnit_det _).mp b.isUnit
  obtain ⟨v,hv⟩ := unit
  let t : ℤ_[p] := ((v⁻¹).val.val : ℤ_[p])
  have ht : q t = (v⁻¹).val := by unfold t; rw [map_natCast,ZMod.natCast_zmod_val]
  have hk : M.det * t - 1 ∈ RingHom.ker q := by
    rw [RingHom.mem_ker,map_sub,map_mul,ht,← hv,v.mul_inv,map_one,sub_self]
  have le : RingHom.ker q ≤ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [PadicInt.ker_toZModPow,PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self _ hn.ne')
  have hu : IsUnit M.det := by
    by_contra h
    have hm : M.det ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
      rwa [IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
    have h1 := (IsLocalRing.maximalIdeal ℤ_[p]).sub_mem (Ideal.mul_mem_right t _ hm) (le hk)
    rw [sub_sub_cancel] at h1
    exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp h1)) isUnit_one
  obtain ⟨a,ha⟩ := (Matrix.isUnit_iff_isUnit_det M).mpr hu
  refine ⟨a,Units.ext ?_⟩
  change q.mapMatrix a.val = b.val
  rwa [ha]

theorem integral_conjugacy {X : Type} (f g : X → U)
    (levels : ∀ n, 0 < n → ∃ b : GeneralLinearGroup I (ZMod (p^n)), ∀ x,
      b * GeneralLinearGroup.map (PadicInt.toZModPow n) (f x) =
        GeneralLinearGroup.map (PadicInt.toZModPow n) (g x) * b) :
    ∃ b : U, ∀ x, b * f x = g x * b := by
  apply conjugacy_from_levels
  intro n
  obtain ⟨b,hb⟩ := levels (n+1) (Nat.succ_pos _)
  obtain ⟨a,ha⟩ := lift_finite_matrix (p := p) (Nat.succ_pos n) b
  refine ⟨a,fun x => ?_⟩
  apply reduceAt_anti (⊤ : Subgroup U) (Nat.le_succ n)
  change GeneralLinearGroup.map (PadicInt.toZModPow (n+1)) (a * f x * (g x * a)⁻¹) = 1
  rw [map_mul,map_inv,map_mul,map_mul,ha,hb,mul_inv_cancel]

end Q473Plus.Cad
