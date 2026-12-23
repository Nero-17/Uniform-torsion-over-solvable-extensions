import s09_2267_0
import Mathlib.RingTheory.Valuation.LocalSubring

namespace Q473.CE74.Tensor2267
open scoped TensorProduct
open Module

variable {O : Type*} [CommRing O] [IsDomain O] [ValuationRing O]
    (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]

/-- The local map obtained by domination contracts precisely to O. -/
theorem extend_strict (L : Type*) [Field L] [Algebra K L]
    [Algebra O L] [IsScalarTower O K L] :
    ∃ (V : ValuationSubring L) (f : O →+* V), IsLocalHom f ∧
      (∀ a : O, (f a : L) = algebraMap K L (algebraMap O K a)) ∧
      (letI : Algebra O V := f.toAlgebra
       IsScalarTower O V L) ∧
      ∀ x : K, algebraMap K L x ∈ V ↔ x ∈ Set.range (algebraMap O K) := by
  obtain ⟨V,hV,hlocal⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap O L)
  let f : O →+* V := (algebraMap O L).codRestrict V.toSubring hV
  have fac (a : O) : (f a : L) = algebraMap K L (algebraMap O K a) :=
    IsScalarTower.algebraMap_apply O K L a
  refine ⟨V,f,hlocal,fac,?_,?_⟩
  · letI : Algebra O V := f.toAlgebra
    exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  · intro x
    constructor
    · intro hx
      by_cases hz : x = 0
      · exact ⟨0,(map_zero _).trans hz.symm⟩
      rcases ValuationRing.isInteger_or_isInteger O x with h | ⟨a,ha⟩
      · exact h
      letI : IsLocalHom f := hlocal
      have hu : IsUnit a := by
        apply IsUnit.of_map f
        apply IsUnit.of_mul_eq_one (⟨algebraMap K L x,hx⟩ : V)
        apply Subtype.ext
        change (f a : L) * algebraMap K L x = 1
        rw [fac,ha,← map_mul,inv_mul_cancel₀ hz,map_one]
      obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hu
      refine ⟨b,?_⟩
      apply mul_left_cancel₀ (inv_ne_zero hz)
      rw [inv_mul_cancel₀ hz,← ha,← map_mul,hb,map_one]
    · rintro ⟨a,rfl⟩
      rw [← fac]
      exact (f a).property

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
    {R : Subalgebra O (Matrix ι ι O)} (b : Basis J O R)
    (Ω : Type*) [Field Ω] [Algebra K Ω] [Algebra O Ω]
    [IsScalarTower O K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]

theorem split_valuation (h : (gram (fun i => (b i).val)).det ≠ 0) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L)
      (n : ℕ) (d : Fin n → ℕ) (_ : ∀ i, NeZero (d i))
      (_ : (L ⊗[O] R) ≃ₐ[L] Blocks d L)
      (V : ValuationSubring L) (f : O →+* V), IsLocalHom f ∧
        (∀ a : O, (f a : L) = algebraMap K L (algebraMap O K a)) ∧
        (letI : Algebra O V := f.toAlgebra
         IsScalarTower O V L) ∧
        ∀ x : K, algebraMap K L x ∈ V ↔ x ∈ Set.range (algebraMap O K) := by
  obtain ⟨L,hL,n,d,hd,⟨φ⟩⟩ := (finite_split b K Ω h).2
  exact ⟨L,hL,n,d,hd,φ,extend_strict (O := O) K L⟩

#print axioms extend_strict
#print axioms split_valuation
end Q473.CE74.Tensor2267
