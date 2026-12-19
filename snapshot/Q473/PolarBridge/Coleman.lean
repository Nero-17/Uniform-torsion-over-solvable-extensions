import Q473.PolarBridge.Family
import Q473.PolarBridge.Construct

namespace Q473.PolarBridge

open Q473.Polar Matrix

/-- The rational and real representations are the homology representations
in a rational basis and an orthonormal real basis respectively. -/
theorem finite_endomorphism_rings {ι : Type*}
    (R S A Y : ι → Type*) [∀ i, Ring (R i)] [∀ i, Ring (S i)] [∀ i, NormedRing (A i)]
    [∀ i, StarRing (S i)] [∀ i, StarRing (A i)] [∀ i, Module.Finite ℤ (S i)]
    [∀ i, Algebra ℚ (A i)] [∀ i, FiniteDimensional ℚ (A i)] [∀ i, Nontrivial (A i)]
    (K L : ι → Type*) [∀ i, Field (K i)] [∀ i, Field (L i)]
    [∀ i, Algebra ℚ (K i)] [∀ i, Algebra ℚ (L i)] [∀ i, Algebra (K i) (L i)]
    [∀ i, IsScalarTower ℚ (K i) (L i)]
    [∀ i, FiniteDimensional ℚ (K i)] [∀ i, FiniteDimensional (K i) (L i)]
    (d m : ℕ) (hbase : ∀ i, Module.finrank ℚ (K i) ≤ d)
    (hext : ∀ i, Module.finrank (K i) (L i) ≤ m)
    (points : ∃ C : ℕ, ∀ i, Module.finrank ℚ (L i) ≤ d * m →
      Q473.Height.PointBound (Y i) C)
    (f : ∀ i, S i →+* A i) (hinj : ∀ i, Function.Injective (f i))
    (hf : ∀ i x, f i (star x) = star (f i x))
    (hspan : ∀ i, Submodule.span ℚ (Set.range (f i)) = ⊤)
    (N : ℕ) (rat : ∀ i, A i →ₗ[ℚ] Matrix (Fin N) (Fin N) ℚ)
    (faithful : ∀ i, Function.Injective (rat i))
    (ρ : ∀ i, A i →+* Matrix (Fin N) (Fin N) ℝ)
    (hρ : ∀ i v, ρ i (star v) = (ρ i v)ᵀ)
    (hn : ∀ i v, trace ((ρ i v)ᵀ * ρ i v) = ‖v‖ ^ 2)
    (pair : ∀ i, A i →ₗ[ℚ] A i →ₗ[ℚ] ℚ)
    (hint : ∀ i (x y : S i), ∃ z : ℤ, pair i (f i x) (f i y) = (z : ℚ))
    (htrace : ∀ i x y, (pair i x y : ℝ) = trace ((ρ i x)ᵀ * ρ i y))
    (moduli : ∀ i, ModuliData (Y i) ((ρ i).comp (f i)))
    (split : ∀ i, ZarhinFactor (R i) (S i))
    (rightIdeals : ∀ j, ∃ t : Set (S j), t.Finite ∧
      ∀ a : S j, a * a = a → ∃ b ∈ t, b * b = b ∧ Nonempty (RightIdealIso a b)) :
    ∃ s : Set ι, s.Finite ∧ ∀ i, ∃ j ∈ s, Nonempty (R i ≃+* R j) := by
  have hnorm (i : ι) (x : A i) : (pair i x x : ℝ) = ‖x‖ ^ 2 :=
    (htrace i x x).trans (hn i x)
  have hsym (i : ι) (x y : A i) : pair i x y = pair i y x := by
    suffices (pair i x y : ℝ) = (pair i y x : ℝ) by exact_mod_cast this
    rw [htrace, htrace, ← Matrix.trace_transpose ((ρ i x)ᵀ * ρ i y),
      Matrix.transpose_mul, Matrix.transpose_transpose]
  have hone (i : ι) : ‖(1 : A i)‖ ≤ Real.sqrt N := by
    apply Real.le_sqrt_of_sq_le
    rw [← hn]
    simp
  have hcap (i : ι) : Module.finrank ℚ (A i) ≤ N ^ 2 := by
    simpa [pow_two, Module.finrank_matrix] using
      LinearMap.finrank_le_finrank_of_injective (faithful i)
  refine finite_family_rings_of_bounded_extensions R S A Y K L d m hbase hext points
    f hinj pair hint hsym hnorm hspan (N ^ 2) (Real.sqrt N) (Real.sqrt_nonneg _)
    hone hcap ?_ split rightIdeals
  intro P _ i k r _ hk hr hu
  refine construct_marks (f i) (hinj i) (hf i) (hspan i) ?_ (ρ i) (hρ i) (hn i)
    (moduli i) P k r hk hr hu
  rintro _ ⟨x, rfl⟩
  obtain ⟨z, hz⟩ := hint i x x
  have h : (z : ℝ) = ‖f i x‖ ^ 2 := by
    rw [← hnorm, hz]
    norm_cast
  have hz₀ : (0 : ℝ) ≤ z := by rw [h]; exact sq_nonneg _
  have hpos : 0 ≤ z := by exact_mod_cast hz₀
  refine ⟨z.toNat, ?_⟩
  change ‖f i x‖ ^ 2 = _
  rw [← h, ← Int.cast_natCast, Int.toNat_of_nonneg hpos]

end Q473.PolarBridge
