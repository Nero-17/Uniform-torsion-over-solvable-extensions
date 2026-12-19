import Q473.PolarBridge.RealLattice
import Q473.PolarBridge.CoordinateChange
import Q473.PolarBridge.Scaled
import Q473.PolarBridge.Mixed
import Q473.PolarBridge.LatticeSandwich

namespace Q473.PolarBridge

open Q473.Polar

variable {A E Y : Type*} [NormedRing A] [Algebra ℚ A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {i P n : ℕ}

abbrev shortPair (L : AddSubgroup A) (r : ℝ) :=
  (L.prod L) ⊓ ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup

abbrev shortIntegral (L : AddSubgroup A) (r : ℝ) :=
  fourthLattice L ⊓ (fourthShort L r).toAddSubgroup

noncomputable abbrev moved (L : AddSubgroup A) (r : ℝ) (Z : (A × A) →+ (A × A)) (s : PolarPrime P) :=
  transportedIntersection (fourthLattice L) (fourthShort L r) (fourT Z s)

theorem scaled_inside (L : AddSubgroup A) (r : ℝ) (Z : (A × A) →+ (A × A))
    (hZ : ∀ x ∈ L.prod L, Z x ∈ L.prod L) (s : PolarPrime P) :
    multiples s.p (moved L r Z s) ≤ shortIntegral L r := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨scaled_mem_fourthLattice Z s L r hZ hv,
    (fourthShort L r).toAddSubgroup.nsmul_mem hv.2 s.p⟩

theorem short_inside (L : AddSubgroup A) (r : ℝ) (Z : (A × A) →+ (A × A))
    (hZ : ∀ x ∈ L.prod L, Z x ∈ L.prod L) (s : PolarPrime P)
    (x : Fin 4 → A) (hx : x ∈ shortIntegral L r) : s.p • x ∈ moved L r Z s := by
  rw [moved, transportedIntersection_mem, map_nsmul]
  exact ⟨(fourT_clear L Z hZ s x hx.1).2, (fourthShort L r).toAddSubgroup.nsmul_mem hx.2 _⟩

theorem marks_from_shear
    (L : AddSubgroup A) (r : ℝ) (Z : (A × A) →+ (A × A))
    (hZ : ∀ x ∈ L.prod L, Z x ∈ L.prod L)
    (small : ↥(shortPair L r) ≃+ (Fin (2 * i) → ℤ))
    (large : ↥(L.prod L) ≃+ (Fin n → ℤ))
    (π : ↥(L.prod L) →+ ↥(shortPair L r))
    (hπ : ∀ y, π (polarInclusion (L.prod L) ((shortSpan L r).prod (shortSpan L r)) y) = y)
    (φ : ↥(L.prod L) →+ ℤ)
    (hφ : ∀ y, φ (polarInclusion (L.prod L) ((shortSpan L r).prod (shortSpan L r)) y) = 0)
    (x₀ : ↥(shortPair L r))
    (hx : φ (polarRestriction Z (L.prod L) ((shortSpan L r).prod (shortSpan L r)) hZ x₀) = -1)
    (b : (Fin 4 → A) →+ E) (hdim : Module.finrank ℝ E = 4 * i)
    (hb : Set.InjOn b (fourthShort L r : Set (Fin 4 → A)))
    (hmetric : ∀ v ∈ fourthShort L r, ‖b v‖ ^ 2 = ∑ k, ‖v k‖ ^ 2)
    [DiscreteTopology (realImage b (shortIntegral L r))]
    [IsZLattice ℝ (realImage b (shortIntegral L r))]
    (point : PolarPrime P → Y)
    (marked : ∀ s t, point s = point t →
      ∃ f : (Fin 4 → A) ≃ₗ[ℚ] (Fin 4 → A),
        (∀ x, f x ∈ fourthLattice L ↔ x ∈ fourthLattice L) ∧
        (∀ x, ∑ k, ‖fourT Z t (f x) k‖ ^ 2 = ∑ k, ‖fourT Z s x k‖ ^ 2)) :
    Nonempty (MarkedIntersections Y L i P r) := by
  obtain ⟨D, hD⟩ := exists_intersection_coordinates small large
    (polarInclusion (L.prod L) ((shortSpan L r).prod (shortSpan L r)))
    (polarRestriction Z (L.prod L) ((shortSpan L r).prod (shortSpan L r)) hZ)
    π hπ φ hφ x₀ hx
  let O := realImage b (shortIntegral L r)
  let M := fun s : PolarPrime P => realImage b (moved L r Z s)
  let S := fun s : PolarPrime P => realImage b (multiples s.p (moved L r Z s))
  have inside (s : PolarPrime P) : S s ≤ O := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x, scaled_inside L r Z hZ s hx, rfl⟩
  have scale (s : PolarPrime P) (x : E) : x ∈ S s ↔ ∃ y ∈ M s, s.p • y = x :=
    scale_realImage b _ _ _
  letI : ∀ s, DiscreteTopology (M s) := fun s =>
    sandwich_discrete O (M s) s.prime.pos
      (fun x hx => inside s ((scale s _).mpr ⟨x,hx,rfl⟩))
  letI : ∀ s, IsZLattice ℝ (M s) := by
    intro s
    apply sandwich_isZLattice O (M s) s.prime.pos
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨s.p • x, short_inside L r Z hZ s x hx, map_nsmul b s.p x⟩
  let j := fun s : PolarPrime P => coordinatePairMap small (mixedMap L r s)
  have jr (s : PolarPrime P) : (j s).range = shortIntegral L r := by
    unfold j
    rw [coordinatePairMap_range, mixedMap_range] <;> rfl
  have inj (s : PolarPrime P) : Set.InjOn b (moved L r Z s : Set (Fin 4 → A)) :=
    fun _ hx _ hy => hb hx.2 hy.2
  refine fourfold_marks L r D point hdim O M S scale inside
    (fun s => b.comp (j s)) ?_ ?_ (fourT Z) (fourT_clear L Z hZ)
    (fun s => imageEquiv b _ (inj s)) ?_ marked
  · intro s
    rw [range_realImage, jr]
  · intro s
    have hle : multiples s.p (moved L r Z s) ≤ (j s).range := by
      rw [jr]
      exact scaled_inside L r Z hZ s
    have hbi : Set.InjOn b ((j s).range : Set (Fin 4 → A)) := by
      rw [jr]
      exact fun _ hx _ hy => hb hx.2 hy.2
    change (realImage b (multiples s.p (moved L r Z s))).toAddSubgroup.comap (b.comp (j s)) = _
    rw [pullback_realImage b (j s) _ hle hbi]
    exact coordinatePairMap_pullback small (mixedMap L r s) _ s.p _ _ D (hD s.p)
      (fun x y => scaled_pair_mem_iff Z s L r hZ x y)
  · intro s x
    exact hmetric x.val x.property.2

end Q473.PolarBridge
