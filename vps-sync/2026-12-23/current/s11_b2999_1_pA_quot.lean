import Mathlib

namespace Q473.PAQuot2999
open IsLocalRing

variable (p : ℕ) [Fact p.Prime] (A : Type*) [Ring A] [Algebra ℤ_[p] A]

def P : Ideal A where
  carrier := {x | ∃ y : A, (p : ℤ_[p]) • y = x}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x + y, smul_add _ _ _⟩
  smul_mem' := by
    rintro a _ ⟨x, rfl⟩
    exact ⟨a * x, smul_comm (p : ℤ_[p]) a x⟩

theorem mem_P (x : A) : x ∈ P p A ↔ ∃ y : A, (p : ℤ_[p]) • y = x := Iff.rfl

instance twoSided : (P p A).IsTwoSided where
  mul_mem_of_left := by
    rintro _ b ⟨x, rfl⟩
    exact ⟨x * b, (smul_mul_assoc (p : ℤ_[p]) x b).symm⟩

theorem restrict_P :
    (P p A).restrictScalars ℤ_[p] = maximalIdeal ℤ_[p] • (⊤ : Submodule ℤ_[p] A) := by
  rw [PadicInt.maximalIdeal_eq_span_p]
  apply le_antisymm
  · intro x hx
    obtain ⟨y, rfl⟩ := (mem_P p A x).mp hx
    exact Submodule.smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) Submodule.mem_top
  · apply Submodule.smul_le.mpr
    intro r hr x _
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hr
    exact ⟨s • x, (mul_smul (p : ℤ_[p]) s x).symm⟩

variable [Module.Finite ℤ_[p] A]

theorem finite_quot : Finite (A ⧸ P p A) := by
  change Finite (A ⧸ (P p A).restrictScalars ℤ_[p])
  rw [restrict_P]
  letI : Finite (ℤ_[p] ⧸ maximalIdeal ℤ_[p]) :=
    Finite.of_equiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv
  letI : Subsingleton (A ⧸ (⊤ : Submodule ℤ_[p] A)) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Submodule.finite_quotient_smul (maximalIdeal ℤ_[p]) Module.Finite.fg_top

theorem artinian_quot : IsArtinianRing (A ⧸ P p A) := by
  letI := finite_quot p A
  exact isArtinian_of_finite

end Q473.PAQuot2999
