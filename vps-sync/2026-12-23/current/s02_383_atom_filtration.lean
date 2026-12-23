import Q473Plus.Exact.AtomCoordinates

namespace Q473Plus.Exact.AtomFiltration383

open Module

variable {p : ℕ} [Fact p.Prime] {A W R : Type*}
    [LieRing A] [LieAlgebra ℚ_[p] A] [LieAlgebra.IsSemisimple ℚ_[p] A]
    [Fintype (SimpleIndex ℚ_[p] A)] [Fintype R]
    [NormedAddCommGroup W] [NormedSpace ℚ_[p] W] [FiniteDimensional ℚ_[p] W]
    {S : Submodule ℚ_[p] W} (E : A ≃ₗ[ℚ_[p]] S) (b : Basis R ℚ_[p] S)
    (i : SimpleIndex ℚ_[p] A)

/-- A single component is tested. Its entire kernel survives at every depth. -/
def F (r : ℤ) : AddSubgroup W where
  carrier := {w | ∃ x : S, (x : W) = w ∧
    ∀ j, ‖atomCoord E b i j x‖ ≤ ‖(p : ℚ_[p]) ^ r‖}
  zero_mem' := ⟨0, rfl, fun j => by rw [map_zero, norm_zero]; exact norm_nonneg _⟩
  add_mem' := by
    rintro _ _ ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    refine ⟨x + y, rfl, fun j => ?_⟩
    rw [map_add]
    exact (Padic.nonarchimedean _ _).trans (max_le (hx j) (hy j))
  neg_mem' := by
    rintro _ ⟨x, rfl, hx⟩
    refine ⟨-x, rfl, fun j => ?_⟩
    rw [map_neg, norm_neg]
    exact hx j

theorem mem_iff (r : ℤ) (x : S) :
    (x : W) ∈ F E b i r ↔ ∀ j, ‖atomCoord E b i j x‖ ≤ ‖(p : ℚ_[p]) ^ r‖ := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact (Subtype.ext hy : y = x) ▸ h
  · exact fun h => ⟨x, rfl, h⟩

theorem kernel_mem (x : S) (h : ∀ j, atomCoord E b i j x = 0) (r : ℤ) :
    (x : W) ∈ F E b i r := by
  apply (mem_iff E b i r x).mpr
  intro j
  rw [h j, norm_zero]
  exact norm_nonneg _

theorem closed (r : ℤ) : IsClosed (F E b i r : Set W) := by
  let U : Set S := ⋂ j : R, {x : S | ‖atomCoord E b i j x‖ ≤ ‖(p : ℚ_[p]) ^ r‖}
  have hU : IsClosed U := isClosed_iInter fun j =>
    isClosed_le (atomCoord E b i j).continuous_of_finiteDimensional.norm continuous_const
  have he : (F E b i r : Set W) = (Subtype.val : S → W) '' U := by
    ext w
    change (∃ x : S, (x : W) = w ∧ ∀ j, ‖atomCoord E b i j x‖ ≤ ‖(p : ℚ_[p]) ^ r‖) ↔ _
    simp only [Set.mem_image, U, Set.mem_iInter, Set.mem_setOf_eq, and_comm]
  rw [he]
  exact S.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isClosedMap U hU

theorem antitone : Antitone (F E b i) := by
  intro r s hrs w hw
  obtain ⟨x, hx, h⟩ := hw
  refine ⟨x, hx, fun j => (h j).trans ?_⟩
  rw [Padic.norm_p_zpow, Padic.norm_p_zpow]
  exact zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (neg_le_neg hrs)

theorem smul_mem_iff (c : ℚ_[p]) (hc : c ≠ 0) (r : ℤ) (w : W) :
    c • w ∈ F E b i (r + c.valuation) ↔ w ∈ F E b i r := by
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hnorm : ‖(p : ℚ_[p]) ^ (r + c.valuation)‖ = ‖c‖ * ‖(p : ℚ_[p]) ^ r‖ := by
    rw [add_comm, zpow_add₀ hp, norm_mul, Padic.norm_p_zpow, Padic.norm_eq_zpow_neg_valuation hc]
  have hs (x : S) : ((c • x : S) : W) ∈ F E b i (r + c.valuation) ↔
      (x : W) ∈ F E b i r := by
    rw [mem_iff, mem_iff]
    apply forall_congr'
    intro j
    rw [map_smul, norm_smul, hnorm, mul_le_mul_iff_right₀ (norm_pos_iff.mpr hc)]
  constructor
  · intro hw
    obtain ⟨y, hy, hyb⟩ := hw
    have hm : w ∈ S := by
      have ht := S.smul_mem c⁻¹ y.property
      rw [hy, inv_smul_smul₀ hc] at ht
      exact ht
    exact (hs ⟨w, hm⟩).mp ⟨y, hy, hyb⟩
  · intro hw
    obtain ⟨x, rfl, hxb⟩ := hw
    exact (hs x).mpr ⟨x, rfl, hxb⟩

theorem image_smul (c : ℚ_[p]) (hc : c ≠ 0) (r : ℤ) :
    (fun w : W => c • w) '' (F E b i r : Set W) = (F E b i (r + c.valuation) : Set W) := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (smul_mem_iff E b i c hc r x).mpr hx
  · intro hw
    refine ⟨c⁻¹ • w, (smul_mem_iff E b i c hc r _).mp ?_, smul_inv_smul₀ hc w⟩
    rwa [smul_inv_smul₀ hc]

end Q473Plus.Exact.AtomFiltration383
