import Mathlib
namespace Q473Plus.Effect.Degree
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
private theorem field_eff (E K : Type) [Field E] [Field K] [Algebra E K] :
    Algebra.IsEffective E K := Algebra.IsEffective.of_faithfullyFlat E K
set_option maxHeartbeats 800000 in
theorem generic_mono_coordinates {R E K I : Type} [CommRing R] [Field E] [Field K] [Algebra E K]
    (f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of (MvPolynomial I R))) (r : R →+* E)
    (hr : ∀ x, (Spec.preimage f).hom (MvPolynomial.C x) = algebraMap E K (r x))
    (joint : ∀ {T : Scheme.{0}} (u v : T ⟶ Spec (CommRingCat.of K)), u ≫ f = v ≫ f →
      u ≫ Spec.map (CommRingCat.ofHom (algebraMap E K)) =
      v ≫ Spec.map (CommRingCat.ofHom (algebraMap E K)) → u = v) :
    IntermediateField.adjoin E (Set.range (fun i => (Spec.preimage f).hom (MvPolynomial.X i))) = ⊤ := by
  let W := IntermediateField.adjoin E (Set.range (fun i => (Spec.preimage f).hom (MvPolynomial.X i)))
  let l : K →+* K ⊗[W] K := Algebra.TensorProduct.includeLeftRingHom
  let t : K →+* K ⊗[W] K := Algebra.TensorProduct.includeRight.toRingHom
  have eff := field_eff W K
  have eq : ∀ x : K, x ∈ W → l x = t x := by
    intro x hx
    have hx' : x ∈ Set.range (algebraMap W K) := ⟨⟨x,hx⟩,rfl⟩
    rw [← eff.eqLocus_includeLeft_includeRight] at hx'
    exact hx'
  have poly : l.comp (Spec.preimage f).hom = t.comp (Spec.preimage f).hom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply,hr]
      exact eq _ (W.algebraMap_mem _)
    · intro i
      exact eq _ (IntermediateField.subset_adjoin E _ (Set.mem_range_self i))
  have scalar : l.comp (algebraMap E K) = t.comp (algebraMap E K) :=
    RingHom.ext (fun x => eq _ (W.algebraMap_mem x))
  have e := joint (Spec.map (CommRingCat.ofHom l)) (Spec.map (CommRingCat.ofHom t))
    (by rw [← Spec.map_preimage f, ← Spec.map_comp, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext poly))
    (by rw [← Spec.map_comp, ← Spec.map_comp]
        exact congrArg Spec.map (CommRingCat.hom_ext scalar))
  have lt : l = t := by
    simpa using congrArg (fun z => (Spec.preimage z).hom) e
  apply top_unique
  intro x _
  have hx : x ∈ Set.range (algebraMap W K) := by
    rw [← eff.eqLocus_includeLeft_includeRight]
    exact DFunLike.congr_fun lt x
  obtain ⟨y,rfl⟩ := hx
  exact y.property
#print axioms generic_mono_coordinates
end Q473Plus.Effect.Degree
