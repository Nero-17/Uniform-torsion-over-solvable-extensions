import Q473VolumeCosetProjection

namespace Q473Plus.Cad
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {H K : Subgroup G}

theorem volume_coset_open_preimage (h : H ≤ K) (hk : IsOpen (K : Set G))
    (U : Set (G ⧸ K)) : IsOpen (volumeCosetProjection h ⁻¹' U) := by
  change IsOpen {x : G | (x : G ⧸ K) ∈ U}
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨{y : G | x⁻¹ * y ∈ K}, ?_, ?_, ?_⟩
  · intro y hy
    have he : (x : G ⧸ K) = (y : G ⧸ K) := QuotientGroup.eq.mpr hy
    change (y : G ⧸ K) ∈ U
    rw [← he]
    exact hx
  · exact hk.preimage (continuous_const.mul continuous_id)
  · change x⁻¹ * x ∈ K
    rw [inv_mul_cancel]
    exact K.one_mem

theorem volume_coset_open_continuous (h : H ≤ K) (hk : IsOpen (K : Set G)) :
    Continuous (volumeCosetProjection h) := by
  rw [continuous_def]
  exact fun U _ => volume_coset_open_preimage h hk U

theorem volume_coset_fixed_measurable (L : ℕ → Subgroup G)
    (ho : ∀ n, IsOpen (L n : Set G))
    [MeasurableSpace (G ⧸ (⨅ n, L n))] [OpensMeasurableSpace (G ⧸ (⨅ n, L n))]
    (γ : G) (n : ℕ) :
    MeasurableSet (volumeCosetProjection (iInf_le L n) ⁻¹'
      {y : G ⧸ L n | γ • y = y}) :=
  (volume_coset_open_preimage (iInf_le L n) (ho n) _).measurableSet

end Q473Plus.Cad
