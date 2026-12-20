import Mathlib

namespace Q473Plus.Cad

variable {ι K V : Type} [Field K] [AddCommGroup V] [Module K V]

def cadBlockAction (σ : Equiv.Perm ι) (g : ι → V ≃ₗ[K] V)
    (x : ι → V) (i : ι) : V := g i (x (σ i))

theorem cad_block_faithful [Nontrivial V]
    (σ τ : Equiv.Perm ι) (g h : ι → V ≃ₗ[K] V)
    (eq : cadBlockAction σ g = cadBlockAction τ h) :
    σ = τ ∧ g = h := by
  classical
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have point (x : ι → V) (i : ι) : g i (x (σ i)) = h i (x (τ i)) :=
    congrFun (congrFun eq x) i
  constructor
  · apply Equiv.ext
    intro i
    by_contra ne
    have e := point (fun j => if j = σ i then v else 0) i
    simp only [if_pos rfl, if_neg (Ne.symm ne), map_zero] at e
    exact hv ((g i).injective (e.trans (map_zero (g i)).symm))
  · funext i
    apply LinearEquiv.ext
    intro x
    exact point (fun _ => x) i

theorem cad_block_orthogonal_sum [Fintype ι]
    (σ : Equiv.Perm ι) (g : ι → V ≃ₗ[K] V) (B : ι → V → V → K)
    (preserve : ∀ i x y, B i (g i x) (g i y) = B (σ i) x y)
    (x y : ι → V) :
    (∑ i, B i (cadBlockAction σ g x i) (cadBlockAction σ g y i)) =
      ∑ i, B i (x i) (y i) := by
  simp only [cadBlockAction, preserve]
  exact Equiv.sum_comp σ (fun i => B i (x i) (y i))

theorem cad_block_zero_rank [Subsingleton V]
    (σ : Equiv.Perm ι) (g : ι → V ≃ₗ[K] V) :
    cadBlockAction σ g = id := by
  funext x
  exact Subsingleton.elim _ _

end Q473Plus.Cad
