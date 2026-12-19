import Q473.Polar.Volume

/-!
An additive norm-preserving equivalence of full integral lattices extends
to a real isometry. This lets the volume comparison use lattice data alone.
-/

namespace Q473.Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Use the real bases induced by an integral basis and its image. -/
theorem exists_linearIsometryEquiv_of_addEquiv (L M : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (e : L ≃+ M) (he : ∀ x : L, ‖(e x : E)‖ = ‖(x : E)‖) :
    ∃ f : E ≃ₗᵢ[ℝ] E, ∀ x : L, f (x : E) = (e x : E) := by
  classical
  let b := Module.finBasis ℤ L
  let b₀ := b.ofZLatticeBasis ℝ L
  let c₀ := (b.map e.toIntLinearEquiv).ofZLatticeBasis ℝ M
  let f := b₀.equiv c₀ (Equiv.refl _)
  have hrestrict : (f.toLinearMap.restrictScalars ℤ).comp L.subtype =
      M.subtype.comp e.toIntLinearEquiv.toLinearMap := by
    apply b.ext
    intro i
    change f (b i : E) = (e (b i) : E)
    rw [← b.ofZLatticeBasis_apply ℝ L i]
    change b₀.equiv c₀ (Equiv.refl _) (b₀ i) = _
    rw [Module.Basis.equiv_apply, Equiv.refl_apply]
    exact ((b.map e.toIntLinearEquiv).ofZLatticeBasis_apply ℝ M i).trans
      (congrArg (fun x : M => (x : E)) (b.map_apply e.toIntLinearEquiv i))
  have hf (x : L) : f (x : E) = (e x : E) := LinearMap.congr_fun hrestrict x
  have hn (x : L) : ‖f (x : E)‖ = ‖(x : E)‖ := by rw [hf, he]
  have hinner (x y : L) : inner ℝ (f (x : E)) (f (y : E)) = inner ℝ (x : E) (y : E) := by
    have hadd := hn (x + y)
    rw [Submodule.coe_add, map_add] at hadd
    rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      hadd, hn, hn]
  have hgram (i j) : inner ℝ (f (b₀ i)) (f (b₀ j)) = inner ℝ (b₀ i) (b₀ j) := by
    simp only [b₀, Module.Basis.ofZLatticeBasis_apply]
    exact hinner _ _
  have hall (x y : E) : inner ℝ (f x) (f y) = inner ℝ x y := by
    rw [← b₀.sum_repr x, ← b₀.sum_repr y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
      real_inner_smul_right, hgram]
  exact ⟨f.isometryOfInner hall, hf⟩

theorem exists_linearIsometry_of_addEquiv (L M : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (e : L ≃+ M) (he : ∀ x : L, ‖(e x : E)‖ = ‖(x : E)‖) :
    ∃ f : E ≃ₗᵢ[ℝ] E, ∀ x : E, x ∈ L ↔ f x ∈ M := by
  obtain ⟨f, hf⟩ := exists_linearIsometryEquiv_of_addEquiv L M e he
  refine ⟨f, ?_⟩
  intro x
  constructor
  · intro hx
    rw [show f x = (e ⟨x, hx⟩ : E) from hf ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  · intro hx
    obtain ⟨y, hy⟩ := e.surjective ⟨f x, hx⟩
    have hyx : (y : E) = x := f.injective ((hf y).trans (congrArg Subtype.val hy))
    exact hyx ▸ y.property

theorem covolume_eq_of_addEquiv [MeasurableSpace E] [BorelSpace E]
    (L M : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (e : L ≃+ M) (he : ∀ x : L, ‖(e x : E)‖ = ‖(x : E)‖) :
    ZLattice.covolume L = ZLattice.covolume M := by
  obtain ⟨f, hf⟩ := exists_linearIsometry_of_addEquiv L M e he
  exact covolume_eq_of_isometry L M f hf

end Q473.Polar
