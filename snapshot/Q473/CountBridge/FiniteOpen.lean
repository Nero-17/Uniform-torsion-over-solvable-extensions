import Q473.CountBridge.AffineDominant
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Simultaneous shrinking of the finite and the relative parts of an affine map. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
namespace Q473.CountBridge

universe u
variable {U B A : Scheme.{u}} {k : Type u} [Field k]

/-- The fibre through the generic point is discrete, so it contains only that point.
The image of the complement of the chosen open is closed and misses this fibre. -/
theorem finite_open_inside_generic [IsIntegral B] (π : B ⟶ A)
    [AlgebraicGeometry.IsFinite π] (V : B.Opens) (hv : Nonempty V) :
    ∃ W : A.Opens, IsAffineOpen W ∧ π (genericPoint B) ∈ W ∧ π ⁻¹ᵁ W ≤ V := by
  let O : A.Opens := ⟨(π '' (V : Set B)ᶜ)ᶜ,
    (π.isClosedMap _ V.isOpen.isClosed_compl).isOpen_compl⟩
  have ho : π (genericPoint B) ∈ O := by
    rintro ⟨b, hb, he⟩
    have eq : genericPoint B = b :=
      (π.isDiscrete_preimage_singleton (π (genericPoint B))).eq_of_specializes
        (genericPoint_specializes b) rfl he
    apply hb
    rw [← eq]
    exact (genericPoint_specializes hv.some.val).mem_open V.isOpen hv.some.property
  obtain ⟨W, hW, hm, hsub⟩ := exists_isAffineOpen_mem_and_subset ho
  refine ⟨W, hW, hm, ?_⟩
  intro b hb
  by_contra hn
  exact hsub hb ⟨b, hn, rfl⟩

theorem finite_open_inside [IsIntegral B] (π : B ⟶ A)
    [AlgebraicGeometry.IsFinite π] (V : B.Opens) (hv : Nonempty V) :
    ∃ W : A.Opens, IsAffineOpen W ∧ Nonempty W ∧ π ⁻¹ᵁ W ≤ V := by
  obtain ⟨W, hW, hm, hsub⟩ := finite_open_inside_generic π V hv
  exact ⟨W, hW, ⟨⟨_, hm⟩⟩, hsub⟩

/-- Passing between two restrictions is itself a base change. -/
theorem restrict_to_smaller_open (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (x : U ⟶ B) {D V : B.Opens} (h : D ≤ V) (hp : P (x ∣_ V)) : P (x ∣_ D) := by
  have sq : IsPullback (x ∣_ D) (U.homOfLE (x.preimage_mono h)) (B.homOfLE h) (x ∣_ V) := by
    refine .of_bot ?_ ?_ (isPullback_morphismRestrict x V)
    · simpa only [Scheme.homOfLE_ι] using isPullback_morphismRestrict x D
    · simp [← cancel_mono V.ι]
  exact MorphismProperty.of_isPullback sq.flip hp

private theorem restrict_branches (x : U ⟶ B) {D V : B.Opens} (h : D ≤ V)
    (hx : AlgebraicGeometry.IsFinite (x ∣_ V) ∨ ∃ e : ℕ, 0 < e ∧
      SmoothOfRelativeDimension e (x ∣_ V) ∧ GeometricallyIrreducible (x ∣_ V)) :
    AlgebraicGeometry.IsFinite (x ∣_ D) ∨ ∃ e : ℕ, 0 < e ∧
      SmoothOfRelativeDimension e (x ∣_ D) ∧ GeometricallyIrreducible (x ∣_ D) := by
  rcases hx with hf | ⟨e, he, hs, hg⟩
  · exact Or.inl (restrict_to_smaller_open (@AlgebraicGeometry.IsFinite) x h hf)
  · exact Or.inr ⟨e, he, restrict_to_smaller_open (@SmoothOfRelativeDimension e) x h hs,
      restrict_to_smaller_open (@GeometricallyIrreducible) x h hg⟩

/-- Shrink on the bottom scheme. The entire finite preimage lies inside the
prescribed open, and the relative map retains its properties by base change. -/
theorem finite_shrink_factorisation [IsIntegral B]
    (x : U ⟶ B) [IsAffineHom x] [IsDominant x]
    (π : B ⟶ A) [AlgebraicGeometry.IsFinite π] (s : A ⟶ ptSpec k)
    (V : B.Opens) (hv : Nonempty V) (hs : Smooth (V.ι ≫ π ≫ s))
    (hx : AlgebraicGeometry.IsFinite (x ∣_ V) ∨ ∃ e : ℕ, 0 < e ∧
      SmoothOfRelativeDimension e (x ∣_ V) ∧ GeometricallyIrreducible (x ∣_ V)) :
    ∃ (T C W : Scheme.{u}) (j : T ⟶ U) (a : W ⟶ A) (p : C ⟶ W) (y : T ⟶ C),
      Nonempty T ∧ IsOpenImmersion j ∧ IsOpenImmersion a ∧
      IsAffine W ∧ AlgebraicGeometry.IsFinite p ∧ j ≫ x ≫ π = y ≫ p ≫ a ∧
      (AlgebraicGeometry.IsFinite y ∨ ∃ e : ℕ, 0 < e ∧ SmoothOfRelativeDimension e y ∧
        GeometricallyIrreducible y ∧ IsAffine T ∧ Smooth (p ≫ a ≫ s) ∧ IrreducibleSpace C) := by
  obtain ⟨W, hW, hm, hsub⟩ := finite_open_inside_generic π V hv
  let D := π ⁻¹ᵁ W
  have hn : Nonempty D.toScheme := ⟨⟨genericPoint B, hm⟩⟩
  have hi : IsIntegral D.toScheme := isIntegral_of_isOpenImmersion D.ι
  obtain ⟨u, hu⟩ := x.denseRange.exists_mem_open D.isOpen ⟨genericPoint B, hm⟩
  refine ⟨x ⁻¹ᵁ D, D, W, (x ⁻¹ᵁ D).ι, W.ι, π ∣_ W, x ∣_ D, ⟨⟨u, hu⟩⟩,
    inferInstance, inferInstance, hW, inferInstance, ?_, ?_⟩
  · rw [morphismRestrict_ι, morphismRestrict_ι_assoc]
  · rcases restrict_branches x hsub hx with hf | ⟨e, he, hd, hg⟩
    · exact Or.inl hf
    · refine Or.inr ⟨e, he, hd, hg, (hW.preimage π).preimage x, ?_, inferInstance⟩
      rw [morphismRestrict_ι_assoc, ← Scheme.homOfLE_ι_assoc B hsub]
      infer_instance

/-- Over a perfect field the smooth open on the finite model can be selected
inside the given good locus for the relative map. -/
theorem finite_shrink_factorisation_of_perfect [PerfectField k] [IsIntegral B]
    (x : U ⟶ B) [IsAffineHom x] [IsDominant x]
    (π : B ⟶ A) [AlgebraicGeometry.IsFinite π] (s : A ⟶ ptSpec k)
    [LocallyOfFiniteType (π ≫ s)] (V : B.Opens) (hv : Nonempty V)
    (hx : AlgebraicGeometry.IsFinite (x ∣_ V) ∨ ∃ e : ℕ, 0 < e ∧
      SmoothOfRelativeDimension e (x ∣_ V) ∧ GeometricallyIrreducible (x ∣_ V)) :
    ∃ (T C W : Scheme.{u}) (j : T ⟶ U) (a : W ⟶ A) (p : C ⟶ W) (y : T ⟶ C),
      Nonempty T ∧ IsOpenImmersion j ∧ IsOpenImmersion a ∧
      IsAffine W ∧ AlgebraicGeometry.IsFinite p ∧ j ≫ x ≫ π = y ≫ p ≫ a ∧
      (AlgebraicGeometry.IsFinite y ∨ ∃ e : ℕ, 0 < e ∧ SmoothOfRelativeDimension e y ∧
        GeometricallyIrreducible y ∧ IsAffine T ∧ Smooth (p ≫ a ≫ s) ∧ IrreducibleSpace C) := by
  obtain ⟨D, _, hn, hsub, hs, _⟩ := smooth_affine_inside (π ≫ s) V V.isOpen
    ⟨hv.some.val, hv.some.property⟩
  exact finite_shrink_factorisation x π s D hn hs (restrict_branches x (show D ≤ V from hsub) hx)

end Q473.CountBridge
