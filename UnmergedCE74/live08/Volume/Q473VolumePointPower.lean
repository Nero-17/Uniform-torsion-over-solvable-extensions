import Q473VolumePointFiltration
import Q473VolumeLocalLength

open Module
namespace Q473Plus.Cad

theorem volume_point_power_filtration (K : Type) [Field K]
    {R : Type} [CommRing R] [IsDomain R] [Algebra K R]
    (z : R) (hz : z ≠ 0)
    [∀ j : ℕ, FiniteDimensional K (R ⧸ (Ideal.span {z} : Ideal R) ^ j)]
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
    (residue : (R ⧸ (Ideal.span {z} : Ideal R)) ≃ₗ[K] L)
    (e : ℕ) (p : Polynomial ℝ) (deg : p.natDegree = 0) (m : ℝ)
    (sample : p.eval m =
      (finrank K (R ⧸ (Ideal.span {z} : Ideal R) ^ e) : ℝ)) :
    finrank K (R ⧸ (Ideal.span {z} : Ideal R) ^ e) = e * finrank K L ∧
    ((0 : ℕ).factorial : ℝ) * p.coeff 0 = ((e * finrank K L : ℕ) : ℝ) := by
  classical
  let V := fun j : ℕ => R ⧸ (Ideal.span {z} : Ideal R) ^ j
  have start : finrank K (V 0) = 0 := by
    simpa only [zero_mul] using volume_truncated_length K z hz 0
  have layer (j : ℕ) : ∃ q : V (j+1) →ₗ[K] L,
      Function.Surjective q ∧ Nonempty (LinearMap.ker q ≃ₗ[K] V j) := by
    rw [Nat.add_comm j 1]
    let f := (volumeResidue z j).restrictScalars K
    refine ⟨residue.toLinearMap.comp f,
      residue.surjective.comp (show Function.Surjective f from volumeResidue_onto z j), ?_⟩
    have ker : LinearMap.ker (residue.toLinearMap.comp f) = LinearMap.ker f := by
      ext x
      rw [LinearMap.mem_ker, LinearMap.mem_ker]
      change residue (f x) = 0 ↔ f x = 0
      exact ⟨fun h => residue.injective (h.trans (map_zero residue).symm),
        fun h => by rw [h, map_zero]⟩
    rw [ker]
    exact ⟨volumeResidueKernelEquiv K z hz j⟩
  choose q onto exactStep using layer
  let labels : Fin e ≃ Σ _ : Unit, Fin e :=
    { toFun := fun i => ⟨(), i⟩
      invFun := fun a => a.2
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨⟩,i⟩; rfl }
  have h := volume_point_filtered_sections (K := K) (fun _ : Unit => L)
    (fun _ => e) e labels V start (fun i => q i.val) (fun i => onto i.val)
    (fun i => (exactStep i.val).some) p deg m sample
  simpa only [Fintype.sum_unique, V] using h

end Q473Plus.Cad
