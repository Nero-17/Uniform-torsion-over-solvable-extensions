import Mathlib
namespace Q473Plus
variable {G R : Type} [Group G] [CommRing R] [Algebra ℚ R] (σ : G →* (R ≃ₐ[ℚ] R))

def invariantAlgebra : Subalgebra ℚ R where
  carrier := {x | ∀ g, σ g x = x}
  zero_mem' := fun _ => map_zero _
  one_mem' := fun _ => map_one _
  add_mem' := fun hx hy g => by rw [map_add,hx g,hy g]
  mul_mem' := fun hx hy g => by rw [map_mul,hx g,hy g]
  algebraMap_mem' := fun q g => (σ g).commutes q

theorem mem_invariantAlgebra (x : R) :
    x ∈ invariantAlgebra σ ↔ ∀ g : G, σ g x = x := Iff.rfl

theorem invariant_finite [Finite G] [Algebra.FiniteType ℚ R] :
    Algebra.FiniteType ℚ (invariantAlgebra σ) ∧ Module.Finite (invariantAlgebra σ) R := by
  letI := MulSemiringAction.compHom R σ
  have : Algebra.IsInvariant (invariantAlgebra σ) R G :=
    ⟨fun b hb => ⟨⟨b,hb⟩,rfl⟩⟩
  have : Algebra.IsIntegral (invariantAlgebra σ) R :=
    Algebra.IsInvariant.isIntegral (invariantAlgebra σ) R G
  have : Algebra.FiniteType (invariantAlgebra σ) R :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _
  have fin : Module.Finite (invariantAlgebra σ) R := Algebra.IsIntegral.finite
  refine ⟨⟨?_⟩,fin⟩
  exact fg_of_fg_of_fg ℚ (invariantAlgebra σ) R Algebra.FiniteType.out fin.fg_top
    (fun _ _ h => Subtype.ext h)
end Q473Plus

