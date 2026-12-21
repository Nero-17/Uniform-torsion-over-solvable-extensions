import Q473VolumeResidueLayerWeight
import Q473VolumeResidueFibreCount

namespace Q473Plus.Cad
open Module
open scoped Classical

theorem volume_center_residue_mass {K L S C : Type} [Field K] [CharZero K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Fintype S]
    (P : C → Type) [∀ c, Fintype (P c)] (e : C → ℕ)
    (center : S → Σ c, P c) (c : C)
    (chart : ∀ p : P c, Fin (e c) ≃ {s // center s = ⟨c,p⟩})
    (points : P c ≃ (L →ₐ[K] AlgebraicClosure K))
    (N : ℕ) (hN : e c ≤ N)
    (V : ℕ → Type) [∀ j, AddCommGroup (V j)] [∀ j, Module L (V j)]
    [∀ j, Module K (V j)] [∀ j, IsScalarTower K L (V j)]
    (res : ∀ j, j < e c → V j ≃ₗ[L] L) :
    (∑ p : P c, Fintype.card {s // center s = ⟨c,p⟩}) =
      e c * finrank K L ∧
    (∑ p : P c, Fintype.card {s // center s = ⟨c,p⟩}) =
      ∑ j ∈ Finset.range (min (e c) N), finrank K (V j) := by
  haveI : Algebra.IsSeparable K L := inferInstance
  have degree : Fintype.card (P c) = finrank K L := by
    rw [Fintype.card_congr points, AlgHom.card K L (AlgebraicClosure K)]
  have mass : (∑ p : P c, Fintype.card {s // center s = ⟨c,p⟩}) =
      e c * finrank K L := by
    calc
      _ = ∑ _p : P c, e c := by
        refine Finset.sum_congr rfl ?_
        intro p _
        exact (Fintype.card_congr (chart p).symm).trans (Fintype.card_fin _)
      _ = _ := by simp [degree, Nat.mul_comm]
  exact ⟨mass, mass.trans ((volume_residue_layer_weight (K := K) (L := L)
    (e c) N V res).2 hN).symm⟩

end Q473Plus.Cad