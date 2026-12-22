import Q473Plus.Effect.CutPoint
import Q473Plus.Effect.MonoCoordinates
namespace Q473Plus.Effect.Degree
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Payload Payload.GeometricFamily MvPolynomial
variable {R E K J : Type} [Field R] [Field E] [Field K] [Algebra E K]
  (A : Set (MvPolynomial J R)) (d : ℕ)
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
theorem cut_coordinates
    (b : Spec (CommRingCat.of E) ⟶ (coefficientFamily A d).B)
    (f : Spec (CommRingCat.of K) ⟶ (coefficientFamily A d).X)
    (square : f ≫ (coefficientFamily A d).π = Spec.map (CommRingCat.ofHom (algebraMap E K)) ≫ b)
    (mem : f (IsLocalRing.closedPoint K) ∈ (coefficientFamily A d).total)
    (joint : ∀ {T : Scheme.{0}} (u v : T ⟶ Spec (CommRingCat.of K)), u ≫ f = v ≫ f →
      u ≫ Spec.map (CommRingCat.ofHom (algebraMap E K)) =
      v ≫ Spec.map (CommRingCat.ofHom (algebraMap E K)) → u = v) :
    ∃ (ι : R →+* E) (a : Fin d → E) (z : J × Fin d → K),
    eval₂ ((algebraMap E K).comp ι) (Sum.elim (algebraMap E K ∘ a) z) (separableOpen R J d) ≠ 0 ∧
    (∀ F ∈ A, ∀ i : Fin d, eval₂ ((algebraMap E K).comp ι) (Sum.elim (algebraMap E K ∘ a) z)
        ((universalResidue d F).coeff i.val) = 0) ∧
    IntermediateField.adjoin E (Set.range z) = ⊤ := by
  let B := MvPolynomial (Fin d) R
  let S := MvPolynomial (Fin d ⊕ J × Fin d) R
  let p : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S) := f
  let u : Spec (CommRingCat.of E) ⟶ Spec (CommRingCat.of B) := b
  let φ : S →+* K := (Spec.preimage p).hom
  let ψ : B →+* E := (Spec.preimage u).hom
  let ι : R →+* E := ψ.comp C
  let a := fun i => ψ (X i)
  let z := fun i => φ (X (Sum.inr i))
  have comp (x : B) : φ (rename Sum.inl x) = algebraMap E K (ψ x) := by
    change p ≫ Spec.map (CommRingCat.ofHom (rename (R := R) (Sum.inl : Fin d → Fin d ⊕ J × Fin d)).toRingHom) =
      Spec.map (CommRingCat.ofHom (algebraMap E K)) ≫ u at square
    rw [← Spec.map_preimage p, ← Spec.map_preimage u, ← Spec.map_comp, ← Spec.map_comp] at square
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective square)) x
  have hc : ∀ x, φ (C x) = algebraMap E K (ι x) := fun x => by have e := comp (C x); rw [rename_C] at e; exact e
  have hx : ∀ i, φ (X (.inl i)) = algebraMap E K (a i) := fun i => by simpa only [rename_X] using comp (X i)
  have ev : φ = eval₂Hom ((algebraMap E K).comp ι) (Sum.elim (algebraMap E K ∘ a) z) := by
    apply MvPolynomial.ringHom_ext
    · intro x; simp; exact hc x
    · rintro (i|i) <;> simp
      · exact hx i
      · rfl
  have test (x : S) : x ∈ (p (IsLocalRing.closedPoint K)).asIdeal ↔
      eval₂ ((algebraMap E K).comp ι) (Sum.elim (algebraMap E K ∘ a) z) x = 0 := by
    rw [← Spec.map_preimage p]
    change φ x ∈ IsLocalRing.maximalIdeal K ↔ _
    rw [IsLocalRing.maximalIdeal_eq_bot, Ideal.mem_bot,ev]
    rfl
  refine ⟨ι,a,z,fun h => mem.1 ((test _).mpr h),fun F h i => (test _).mp (mem.2 F h i),?_⟩
  apply top_unique
  rw [← generic_mono_coordinates p ι hc joint]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i|i,rfl⟩
  · change φ (X (.inl i)) ∈ IntermediateField.adjoin E (Set.range z)
    rw [hx]
    exact IntermediateField.algebraMap_mem _ _
  · exact IntermediateField.subset_adjoin E _ (Set.mem_range_self (f := z) i)
#print axioms cut_coordinates
end Q473Plus.Effect.Degree
