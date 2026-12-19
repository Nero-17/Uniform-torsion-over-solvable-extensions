import Mathlib

/-!
Q473, §3.3. The unscaled intersection lattice is `L`, its image under
multiplication by `p` is `S`, and the reference lattice is `O`.
-/

namespace Q473.Polar

open MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An isometry identifying two lattices preserves their covolumes. -/
theorem covolume_eq_of_isometry (L M : Submodule ℤ E)
    [DiscreteTopology M] [IsZLattice ℝ M]
    (e : E ≃ₗᵢ[ℝ] E) (he : ∀ x : E, x ∈ L ↔ e x ∈ M) :
    ZLattice.covolume L = ZLattice.covolume M := by
  have h : L = ZLattice.comap ℝ M e.toContinuousLinearEquiv.toLinearMap :=
    Submodule.ext he
  rw [h]
  exact ZLattice.covolume_comap M volume volume
    (e := e.toContinuousLinearEquiv) e.measurePreserving

omit [MeasurableSpace E] [BorelSpace E] in
private theorem scaled_lattice_comap (L S : Submodule ℤ E) {p : ℕ} (hp : 0 < p)
    (hs : ∀ x : E, x ∈ S ↔ ∃ y ∈ L, p • y = x) :
    ∃ e : E ≃L[ℝ] E, S = ZLattice.comap ℝ L e.toLinearMap ∧
      ∀ y : E, e.symm y = (p : ℝ) • y := by
  let f := (LinearEquiv.smulOfNeZero ℝ E (p : ℝ) (by positivity)).toContinuousLinearEquiv
  have hf (y : E) : f y = p • y := Nat.cast_smul_eq_nsmul ℝ p y
  refine ⟨f.symm, ?_, fun _ => rfl⟩
  apply Submodule.ext
  intro x
  rw [hs]
  change (∃ y ∈ L, p • y = x) ↔ f.symm x ∈ L
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [← hf, f.symm_apply_apply]
  · intro hx
    exact ⟨f.symm x, hx, (hf _).symm.trans (f.apply_symm_apply x)⟩

/-- Computing both determinants against one real basis accounts for every
factor of the scaling, including in rank zero. -/
theorem covolume_nsmul (L S : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {p : ℕ} (hp : 0 < p) (hs : ∀ x : E, x ∈ S ↔ ∃ y ∈ L, p • y = x) :
    ZLattice.covolume S = (p : ℝ) ^ Module.finrank ℝ E * ZLattice.covolume L := by
  classical
  obtain ⟨e, rfl, he⟩ := scaled_lattice_comap L S hp hs
  let b := Module.finBasis ℤ L
  let b₀ := b.ofZLatticeBasis ℝ L
  let b' := b.ofZLatticeComap ℝ L e.toLinearEquiv
  have hb : ((↑) : ZLattice.comap ℝ L e.toLinearMap → E) ∘ b' =
      fun i => (p : ℝ) • (((↑) : L → E) ∘ b) i := by
    funext i
    simp only [Function.comp_apply, b', Module.Basis.ofZLatticeComap_apply]
    exact he _
  rw [ZLattice.covolume_eq_det_mul_measureReal _ volume b' b₀,
    ZLattice.covolume_eq_det_mul_measureReal L volume b b₀, hb,
    b₀.det.map_smul_univ (fun _ => (p : ℝ)) (((↑) : L → E) ∘ b),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    congrArg (fun n : ℕ => (p : ℝ) ^ n) (ZLattice.rank ℝ L),
    smul_eq_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (p : ℝ) ^ Module.finrank ℝ E),
    mul_assoc]

/-- The index can be computed in any group of integral coordinates mapping
onto the reference lattice. The coordinate map need not be injective. -/
theorem covolume_scaled_index (L S O : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology O] [IsZLattice ℝ O]
    {p : ℕ} (hp : 0 < p) (hs : ∀ x : E, x ∈ S ↔ ∃ y ∈ L, p • y = x)
    (hle : S ≤ O) {A : Type*} [AddCommGroup A]
    (j : A →+ E) (hj : j.range = O.toAddSubgroup) (H : AddSubgroup A)
    (hH : S.toAddSubgroup.comap j = H) :
    (H.index : ℝ) * ZLattice.covolume O =
      (p : ℝ) ^ Module.finrank ℝ E * ZLattice.covolume L := by
  rw [← covolume_nsmul L S hp hs, ← hH, AddSubgroup.index_comap, hj]
  obtain ⟨e, rfl, _⟩ := scaled_lattice_comap L S hp hs
  exact ((div_eq_iff (ZLattice.covolume_ne_zero O volume)).mp
    (ZLattice.covolume_div_covolume_eq_relIndex' _ O hle)).symm

theorem covolume_ratio_of_scaled_index (L S O : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology O] [IsZLattice ℝ O]
    {p : ℕ} (hp : 0 < p) (hs : ∀ x : E, x ∈ S ↔ ∃ y ∈ L, p • y = x)
    (hle : S ≤ O) {A : Type*} [AddCommGroup A]
    (j : A →+ E) (hj : j.range = O.toAddSubgroup) (H : AddSubgroup A)
    (hH : S.toAddSubgroup.comap j = H) :
    ZLattice.covolume L / ZLattice.covolume O =
      (H.index : ℝ) / (p : ℝ) ^ Module.finrank ℝ E := by
  apply (div_eq_div_iff (ZLattice.covolume_ne_zero O volume)
    (by positivity : (p : ℝ) ^ Module.finrank ℝ E ≠ 0)).mpr
  rw [mul_comm, covolume_scaled_index L S O hp hs hle j hj H hH]

end Q473.Polar
