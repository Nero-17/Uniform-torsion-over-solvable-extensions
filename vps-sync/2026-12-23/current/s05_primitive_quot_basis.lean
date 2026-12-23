import Mathlib

namespace Q473.CE74.Primitive1349

/-- Forget the scalar structure before specializing to the integers.
This keeps the quotient module action separate from canonical zsmul. -/
private noncomputable def rangeAddEquiv {R A B : Type*} [CommRing R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (f : A →ₗ[R] B) : LinearMap.range f ≃+ (A ⧸ LinearMap.ker f) :=
  f.quotKerEquivRange.symm.toAddEquiv

private theorem transport_basis {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {n : ℕ} (b : Module.Basis (Fin n) ℤ A) (e : A ≃+ B) :
    Nonempty (Module.Basis (Fin n) ℤ B) :=
  ⟨b.map e.toIntLinearEquiv⟩

/-- The image of the lattice in the rational quotient is finite over ℤ
and torsion-free, even if the original map is not injective. -/
theorem quotient_basis {E V : Type*} [AddCommGroup E] [Module ℤ E]
    [Module.Finite ℤ E] [AddCommGroup V] [Module ℚ V]
    (ι : E →ₗ[ℤ] V) (S : Submodule ℚ V) :
    ∃ n : ℕ, Nonempty (Module.Basis (Fin n) ℤ
      (E ⧸ (S.restrictScalars ℤ).comap ι)) := by
  let f : E →ₗ[ℤ] (V ⧸ S) := (S.mkQ.restrictScalars ℤ).comp ι
  have hker : LinearMap.ker f = (S.restrictScalars ℤ).comap ι := by
    rw [show f = (S.mkQ.restrictScalars ℤ).comp ι from rfl,
      LinearMap.ker_comp, LinearMap.ker_restrictScalars, Submodule.ker_mkQ]
  have : Module.IsTorsionFree ℤ (V ⧸ S) := Module.IsTorsionFree.trans ℚ
  obtain ⟨n, b⟩ : Σ n : ℕ, Module.Basis (Fin n) ℤ (LinearMap.range f) :=
    Module.basisOfFiniteTypeTorsionFree'
  rw [← hker]
  exact ⟨n, transport_basis b (rangeAddEquiv f)⟩

end Q473.CE74.Primitive1349
