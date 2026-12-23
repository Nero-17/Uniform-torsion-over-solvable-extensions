import Mathlib

namespace Q473.CE74.Primitive1440

variable {E : Type*} [AddCommGroup E] [Module ℤ E]

def multiples (p : ℕ) (M : Type*) [AddCommMonoid M] [Module ℤ M] : Submodule ℤ M :=
  LinearMap.range ((p : ℤ) • (LinearMap.id : M →ₗ[ℤ] M))

-- Use precisely the module scalar actions used in the definition of multiples.
private theorem mapMultiple {M N : Type*} [AddCommMonoid M] [Module ℤ M]
    [AddCommMonoid N] [Module ℤ N] (g : M →ₗ[ℤ] N) (p : ℕ) (x : M) :
    g (((p : ℤ) • (LinearMap.id : M →ₗ[ℤ] M)) x) =
      ((p : ℤ) • (LinearMap.id : N →ₗ[ℤ] N)) (g x) := by
  simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]

-- Keep the quotient module structure used by O.mkQ throughout the composition.
attribute [local instance 2000] Submodule.Quotient.module

theorem primitive_reduce {ι : Type*} (p : ℕ) (hp : p.Prime)
    (O : Submodule ℤ E) (b : Module.Basis ι ℤ (E ⧸ O))
    (i : ι) (z : E) (hz : O.mkQ z = b i) :
    ∃ F : (E ⧸ multiples p E) →ₗ[ℤ] ((E ⧸ O) ⧸ multiples p (E ⧸ O)),
      (∀ x, F ((multiples p E).mkQ x) = (multiples p (E ⧸ O)).mkQ (O.mkQ x)) ∧
      (∀ x ∈ O, F ((multiples p E).mkQ x) = 0) ∧
      F ((multiples p E).mkQ z) ≠ 0 := by
  classical
  let f := (multiples p (E ⧸ O)).mkQ.comp O.mkQ
  have hk : multiples p E ≤ LinearMap.ker f := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    unfold f
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨O.mkQ x, ?_⟩
    exact (mapMultiple O.mkQ p x).symm
  refine ⟨(multiples p E).liftQ f hk, fun _ => rfl, ?_, ?_⟩
  · intro x hx
    change (multiples p (E ⧸ O)).mkQ (O.mkQ x) = 0
    have ho : O.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero O).mpr hx
    rw [ho, map_zero]
  · change (multiples p (E ⧸ O)).mkQ (O.mkQ z) ≠ 0
    rw [hz, Submodule.mkQ_apply]
    intro h
    obtain ⟨w, hw⟩ := (Submodule.Quotient.mk_eq_zero (multiples p (E ⧸ O))).mp h
    have hc := (mapMultiple (b.coord i) p w).symm.trans (congrArg (b.coord i) hw)
    change (p : ℤ) * b.coord i w = b.coord i (b i) at hc
    have hd : (p : ℤ) ∣ ((1 : ℕ) : ℤ) := by
      refine ⟨b.coord i w, ?_⟩
      rw [hc]
      simp [Module.Basis.coord_apply]
    exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hd))

end Q473.CE74.Primitive1440
