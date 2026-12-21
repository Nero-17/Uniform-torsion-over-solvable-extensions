import CadFaithfulDescent
import Mathlib.FieldTheory.Galois.Infinite

namespace Q473Plus.Cad

open AlgEquiv

theorem frame_kernel_descent2970 {K Ω H : Type*}
    [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    [Group H] [TopologicalSpace H] [DiscreteTopology H]
    (χ : (Ω ≃ₐ[K] Ω) →* H) (cont : Continuous χ) :
    ∃ (L : IntermediateField K Ω) (_ : FiniteDimensional K L) (_ : IsGalois K L),
      L = IntermediateField.fixedField χ.ker ∧ L.fixingSubgroup = χ.ker ∧
      ∃ (r : (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[K] L)) (ψ : (L ≃ₐ[K] L) →* H),
        (∀ σ (x : L), (r σ x : Ω) = σ x.val) ∧ Function.Surjective r ∧
        r.ker = χ.ker ∧ Function.Injective ψ ∧ ψ.comp r = χ ∧
        (∀ σ, ψ (r σ) = χ σ) ∧ ψ.range = χ.range := by
  have hc : IsClosed (χ.ker : Set (Ω ≃ₐ[K] Ω)) :=
    (isClosed_singleton (x := (1 : H))).preimage cont
  have ho : IsOpen (χ.ker : Set (Ω ≃ₐ[K] Ω)) :=
    (isOpen_discrete ({1} : Set H)).preimage cont
  let L := IntermediateField.fixedField χ.ker
  have corr : L.fixingSubgroup = χ.ker :=
    InfiniteGalois.fixingSubgroup_fixedField
      (⟨χ.ker, hc⟩ : ClosedSubgroup (Ω ≃ₐ[K] Ω))
  have fd : FiniteDimensional K L := by
    apply (InfiniteGalois.isOpen_iff_finite L).mp
    rw [corr]
    exact ho
  letI : IsGalois K L := by
    apply (InfiniteGalois.normal_iff_isGalois L).mp
    rw [corr]
    infer_instance
  let r : (Ω ≃ₐ[K] Ω) →* (L ≃ₐ[K] L) := restrictNormalHom L
  have sur : Function.Surjective r := restrictNormalHom_surjective Ω
  have ker : r.ker = χ.ker := L.restrictNormalHom_ker.trans corr
  obtain ⟨ψ, inj, comp, point, image⟩ := faithful_descent_with_range r χ sur ker
  refine ⟨L, fd, inferInstance, rfl, corr, r, ψ, ?_, sur, ker, inj, comp, point, image⟩
  intro σ x
  exact AlgEquiv.restrictNormal_commutes σ L x

end Q473Plus.Cad
