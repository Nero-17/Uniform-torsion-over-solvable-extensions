import Q473.Polar.Bridge
import Q473.Polar.Volume

namespace Q473.PolarBridge

open Q473.Polar

variable {i n : ℕ} {L E V : Type*} [AddCommGroup L] [AddCommGroup E] [AddCommGroup V]

/-- Choose integral coordinates simultaneously for every modulus. The two
changes of basis preserve the divisibility condition in both directions. -/
theorem exists_intersection_coordinates
    (small : L ≃+ (Fin (2 * i) → ℤ)) (large : E ≃+ (Fin n → ℤ))
    (j Z : L →+ E) (π : E →+ L) (hπ : ∀ y, π (j y) = y)
    (φ : E →+ ℤ) (hφ : ∀ y, φ (j y) = 0) (x₀ : L) (hx : φ (Z x₀) = -1) :
    ∃ D : IntersectionCoordinates i, ∀ (p : ℕ) (x y : L),
      (small x, small y) ∈ intersectionLattice p D.j D.Z ↔
      (x, y) ∈ intersectionLattice p j Z := by
  let D : IntersectionCoordinates i := {
    n := n
    j := large.toAddMonoidHom.comp (j.comp small.symm.toAddMonoidHom)
    Z := large.toAddMonoidHom.comp (Z.comp small.symm.toAddMonoidHom)
    π := small.toAddMonoidHom.comp (π.comp large.symm.toAddMonoidHom)
    retract := by
      intro y
      change small (π (large.symm (large (j (small.symm y))))) = y
      rw [AddEquiv.symm_apply_apply, hπ, AddEquiv.apply_symm_apply]
    φ := φ.comp large.symm.toAddMonoidHom
    vanish := by
      intro y
      change φ (large.symm (large (j (small.symm y)))) = 0
      rw [AddEquiv.symm_apply_apply, hφ]
    x₀ := small x₀
    primitive := by
      change φ (large.symm (large (Z (small.symm (small x₀))))) = -1
      rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, hx] }
  refine ⟨D, ?_⟩
  intro p x y
  rw [mem_intersectionLattice, mem_intersectionLattice]
  change (∃ w : Fin n → ℤ, (p ^ 2 : ℕ) • w =
      large (j (small.symm (small y))) - large (Z (small.symm (small x)))) ↔ _
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, ← map_sub]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨large.symm w, large.injective ?_⟩
    rw [map_nsmul, AddEquiv.apply_symm_apply, hw]
  · rintro ⟨w, hw⟩
    refine ⟨large w, ?_⟩
    rw [← map_nsmul, hw]

/-- The coordinate map for the volume formula uses the inverse change
of basis in each of the two blocks. -/
def coordinatePairMap (small : L ≃+ (Fin (2 * i) → ℤ)) (F : L × L →+ V) :
    (Fin (2 * i) → ℤ) × (Fin (2 * i) → ℤ) →+ V :=
  F.comp (small.symm.prodCongr small.symm).toAddMonoidHom

theorem coordinatePairMap_apply (small : L ≃+ (Fin (2 * i) → ℤ)) (F : L × L →+ V)
    (x y : L) : coordinatePairMap small F (small x, small y) = F (x, y) := by
  change F (small.symm (small x), small.symm (small y)) = _
  rw [AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply]

theorem coordinatePairMap_range (small : L ≃+ (Fin (2 * i) → ℤ)) (F : L × L →+ V) :
    (coordinatePairMap small F).range = F.range := by
  apply AddSubgroup.ext
  intro v
  constructor
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨(small.symm x, small.symm y), rfl⟩
  · rintro ⟨⟨x, y⟩, rfl⟩
    exact ⟨(small x, small y), coordinatePairMap_apply small F x y⟩

theorem coordinatePairMap_pullback (small : L ≃+ (Fin (2 * i) → ℤ))
    (F : L × L →+ V) (S : AddSubgroup V) (p : ℕ) (j Z : L →+ E)
    (D : IntersectionCoordinates i)
    (hD : ∀ x y, (small x, small y) ∈ intersectionLattice p D.j D.Z ↔
      (x, y) ∈ intersectionLattice p j Z)
    (hF : ∀ x y, F (x, y) ∈ S ↔ (x, y) ∈ intersectionLattice p j Z) :
    S.comap (coordinatePairMap small F) = intersectionLattice p D.j D.Z := by
  apply AddSubgroup.ext
  rintro ⟨u, v⟩
  obtain ⟨x, rfl⟩ := small.surjective u
  obtain ⟨y, rfl⟩ := small.surjective v
  rw [AddSubgroup.mem_comap, coordinatePairMap_apply, hF, hD]

theorem intersection_index_coordinates (small : L ≃+ (Fin (2 * i) → ℤ))
    (p : ℕ) (j Z : L →+ E) (D : IntersectionCoordinates i)
    (hD : ∀ x y, (small x, small y) ∈ intersectionLattice p D.j D.Z ↔
      (x, y) ∈ intersectionLattice p j Z) :
    (intersectionLattice p D.j D.Z).index = (intersectionLattice p j Z).index := by
  have h : (intersectionLattice p D.j D.Z).comap
      (small.prodCongr small).toAddMonoidHom = intersectionLattice p j Z := by
    apply AddSubgroup.ext
    rintro ⟨x, y⟩
    exact hD x y
  rw [← h]
  exact ((intersectionLattice p D.j D.Z).index_comap_of_surjective
    (f := (small.prodCongr small).toAddMonoidHom) (small.prodCongr small).surjective).symm

/-- The change of integral bases contributes no extra factor to the
scaled covolume formula in real dimension `4 * i`. -/
theorem covolume_coordinate_change {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (small : L ≃+ (Fin (2 * i) → ℤ)) (hdim : Module.finrank ℝ W = 4 * i)
    (M S O : Submodule ℤ W) [DiscreteTopology M] [IsZLattice ℝ M]
    [DiscreteTopology O] [IsZLattice ℝ O] {p : ℕ} (hp : 0 < p)
    (hs : ∀ x : W, x ∈ S ↔ ∃ y ∈ M, p • y = x) (hle : S ≤ O)
    (F : L × L →+ W) (hrange : F.range = O.toAddSubgroup)
    (j Z : L →+ E) (D : IntersectionCoordinates i)
    (hD : ∀ x y, (small x, small y) ∈ intersectionLattice p D.j D.Z ↔
      (x, y) ∈ intersectionLattice p j Z)
    (hF : ∀ x y, F (x, y) ∈ S ↔ (x, y) ∈ intersectionLattice p j Z) :
    ((intersectionLattice p D.j D.Z).index : ℝ) * ZLattice.covolume O =
      (p : ℝ) ^ (4 * i) * ZLattice.covolume M := by
  have h := covolume_scaled_index M S O hp hs hle (coordinatePairMap small F)
    ((coordinatePairMap_range small F).trans hrange) _
    (coordinatePairMap_pullback small F S.toAddSubgroup p j Z D hD hF)
  rw [hdim] at h
  exact h

end Q473.PolarBridge
