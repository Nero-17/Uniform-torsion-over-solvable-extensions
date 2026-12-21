import Q473VolumeBranchRestrictionCompare
import Q473VolumePointPower
open Filter Topology Module
namespace Q473Plus.Cad

/-- The actual restriction image loses exactly its kernel rank at each layer. -/
theorem volume_point_empty_support {C : Type} [Fintype C]
    (marked : Finset C) (e d : C → ℕ) (m : ℕ → ℕ)
    (V : ℕ → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    [∀ k, FiniteDimensional ℂ (V k)]
    {A B : ℕ → C → Type}
    [∀ k i, AddCommGroup (A k i)] [∀ k i, Module ℂ (A k i)]
    [∀ k i, FiniteDimensional ℂ (A k i)]
    [∀ k i, AddCommGroup (B k i)] [∀ k i, Module ℂ (B k i)]
    (res : ∀ k i, A k i →ₗ[ℂ] B k i)
    (split : ∀ᶠ k in atTop, Nonempty (V k ≃ₗ[ℂ]
      (∀ i : ↥marked, ↥(LinearMap.range (res k i.val)))))
    {X : C → Type} (G : ∀ i, X i → Type) [∀ i x, AddCommGroup (G i x)]
    [∀ i x, Module ℂ (G i x)]
    (germ : ∀ k i, A k i →ₗ[ℂ] (∀ x, G i x))
    (separated : ∀ k i, Function.Injective (germ k i))
    (empty : ∀ i ∈ marked, ∀ᶠ k in atTop, ∀ a, res k i a = 0 → ∀ x, germ k i a x = 0)
    (R : C → Type) [∀ i, CommRing (R i)] [∀ i, IsDomain (R i)]
    [∀ i, Algebra ℂ (R i)] (z : ∀ i, R i) (hz : ∀ i, z i ≠ 0)
    [∀ i, ∀ j : ℕ, FiniteDimensional ℂ (R i ⧸ (Ideal.span {z i} : Ideal (R i)) ^ j)]
    (L : C → Type) [∀ i, Field (L i)] [∀ i, Algebra ℂ (L i)]
    [∀ i, FiniteDimensional ℂ (L i)]
    (residue : ∀ i, (R i ⧸ (Ideal.span {z i} : Ideal (R i))) ≃ₗ[ℂ] L i)
    (degree : ∀ i, finrank ℂ (L i) = d i)
    (chart : ∀ i ∈ marked, ∀ᶠ k in atTop, Nonempty
      (A k i ≃ₗ[ℂ] (R i ⧸ (Ideal.span {z i} : Ideal (R i)) ^ e i))) :
    ∃ p : Polynomial ℝ, p.coeff 0 = ((∑ i ∈ marked, e i * d i : ℕ) : ℝ) ∧
      ∀ᶠ k in atTop, (finrank ℂ (V k) : ℝ) = p.eval (m k : ℝ) := by
  classical
  have h := marked_branch_restriction_compare marked e d m V res split 0 1
    (fun _ => 0) (by intros; simp) (by
      intro i hi
      filter_upwards [chart i hi] with k hk
      have dim := (volume_point_power_filtration ℂ (z i) (hz i) (L i) (residue i) (e i)
        (Polynomial.C (finrank ℂ (R i ⧸ (Ideal.span {z i} : Ideal (R i)) ^ e i) : ℝ))
        (by simp) 0 (by simp)).1
      rw [hk.some.finrank_eq, dim, degree i]
      simp) (by
      intro i hi
      filter_upwards [empty i hi] with k hk
      have ker : LinearMap.ker (res k i) = ⊥ := by
        apply bot_unique
        intro a ha
        change a = 0
        apply separated k i
        rw [map_zero]
        exact funext (hk a (LinearMap.mem_ker.mp ha))
      rw [ker]
      simp)
  obtain ⟨p, hp, eval, _⟩ := h
  exact ⟨p, by simpa using hp, eval⟩

#print axioms volume_point_empty_support
end Q473Plus.Cad
