import TowerFibreImage

namespace Q473Plus.Cad

variable {U V B H X : Type} [Group U] [Group V] [Group B] [Group H]

/-- On the fibre, it suffices that the kernel of a single finite permutation
representation act trivially under μ. No faithfulness away from the fibre is needed. -/
theorem finite_fibre_of_layer_kernel (π : U →* V) (μ : U →* B)
    [Finite X] (δ : U →* Equiv.Perm X)
    (sep : π.ker ⊓ δ.ker ≤ μ.ker) :
    (π.ker.map μ : Set B).Finite := by
  classical
  let F := π.ker.map μ
  have lift : ∀ z : F, ∃ a : U, a ∈ π.ker ∧ μ a = z.val := fun z => z.property
  choose r hr he using lift
  have hi : Function.Injective (fun z : F => (δ (r z) : X → X)) := by
    intro z w eq
    have hd : δ (r z) = δ (r w) := Equiv.ext (congrFun eq)
    have hm : (r z)⁻¹ * r w ∈ μ.ker := by
      apply sep
      refine ⟨π.ker.mul_mem (π.ker.inv_mem (hr z)) (hr w), ?_⟩
      change δ ((r z)⁻¹ * r w) = 1
      rw [map_mul, map_inv, hd, inv_mul_cancel]
    change μ ((r z)⁻¹ * r w) = 1 at hm
    rw [map_mul, map_inv, he, he] at hm
    exact Subtype.ext (inv_mul_eq_one.mp hm)
  exact Finite.of_injective _ hi

theorem finite_fibre_of_sheet_action (π : U →* V) (μ : U →* B)
    (γ : U →* H) (S : Subgroup H) [Finite (H ⧸ S)]
    (sep : ∀ a ∈ π.ker, (∀ x : H ⧸ S, γ a • x = x) → μ a = 1) :
    (π.ker.map μ : Set B).Finite := by
  apply finite_fibre_of_layer_kernel π μ ((MulAction.toPermHom H (H ⧸ S)).comp γ)
  intro a ha
  apply sep a ha.1
  intro x
  have h : MulAction.toPermHom H (H ⧸ S) (γ a) = 1 := ha.2
  exact DFunLike.congr_fun h x

end Q473Plus.Cad
