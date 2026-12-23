import Mathlib

namespace Q473.CE74.Commutant2999
open IsLocalRing AdicCompletion

private theorem finiteComplete {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsAdicComplete (maximalIdeal R) M := by
  let I := maximalIdeal R
  apply AdicCompletion.of_bijective_iff.mp
  refine ⟨AdicCompletion.of_injective I M, ?_⟩
  intro y
  obtain ⟨t, rfl⟩ := ofTensorProduct_surjective_of_finite I M y
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a x =>
    obtain ⟨r, rfl⟩ := AdicCompletion.of_surjective I R a
    refine ⟨r • x, ?_⟩
    rw [ofTensorProduct_tmul, map_smul]
    change r • of I M x = algebraMap R (AdicCompletion I R) r • of I M x
    rw [algebraMap_smul]
  | add x y hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨u + v, by rw [map_add, hu, hv, map_add]⟩

theorem commutant_properties {p : ℕ} [Fact p.Prime]
    {G M : Type*} [Group G] [AddCommGroup M] [Module ℤ_[p] M]
    [Module.Free ℤ_[p] M] [Module.Finite ℤ_[p] M]
    (ρ : G →* Module.End ℤ_[p] M) :
    let C := Subalgebra.centralizer ℤ_[p] (Set.range ρ)
    let I := maximalIdeal ℤ_[p]
    Module.Finite ℤ_[p] C ∧ IsAdicComplete I C ∧
      Finite (C ⧸ I • (⊤ : Submodule ℤ_[p] C)) := by
  intro C I
  letI : Module.Finite ℤ_[p] C :=
    Module.Finite.of_injective C.val.toLinearMap (fun _ _ h => Subtype.ext h)
  refine ⟨inferInstance, finiteComplete C, ?_⟩
  letI : Finite (ℤ_[p] ⧸ I) :=
    Finite.of_equiv (ZMod p) (PadicInt.residueField (p := p)).symm.toEquiv
  letI : Subsingleton (C ⧸ (⊤ : Submodule ℤ_[p] C)) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Submodule.finite_quotient_smul I (Module.Finite.fg_top)

#print axioms commutant_properties
end Q473.CE74.Commutant2999
