import Mathlib

namespace Q473Plus.Surface350B

variable {K L W : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Apply radical centrality and the zero-center consequence of semisimplicity
of the derived algebra. The original application supplies these structure results. -/
theorem radical_zero (rad : Submodule K L)
    (perfect : Submodule.span K {z : L | ∃ x y : L, ⁅x,y⁆ = z} = ⊤)
    (central : ∀ z ∈ rad, ∀ x : L, ⁅z,x⁆ = 0)
    (derived_center :
      ∀ z ∈ Submodule.span K {u : L | ∃ x y : L, ⁅x,y⁆ = u},
      (∀ x ∈ Submodule.span K {u : L | ∃ a b : L, ⁅a,b⁆ = u}, ⁅z,x⁆ = 0) → z = 0) :
    rad = ⊥ := by
  rw [perfect] at derived_center
  apply bot_unique
  intro z hz
  rw [derived_center z Submodule.mem_top (fun x _ => central z hz x)]
  exact zero_mem _

/-- An equivariant projection onto a trivial summand kills the action span. -/
theorem no_trivial_summand (act : L → W →ₗ[K] W)
    (full : Submodule.span K {z : W | ∃ x w, act x w = z} = ⊤)
    (S : Submodule K W) (P : W →ₗ[K] W)
    (proj : ∀ w ∈ S, P w = w) (into : ∀ w, P w ∈ S)
    (equiv : ∀ x w, P (act x w) = act x (P w))
    (trivial : ∀ x w, w ∈ S → act x w = 0) : S = ⊥ := by
  have h : (⊤ : Submodule K W) ≤ LinearMap.ker P := by
    rw [← full]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, w, rfl⟩
    change P (act x w) = 0
    rw [equiv]
    exact trivial x _ (into w)
  apply bot_unique
  intro w hw
  have hz : P w = 0 := LinearMap.mem_ker.mp (h Submodule.mem_top)
  rw [(proj w hw).symm.trans hz]
  exact zero_mem _

end Q473Plus.Surface350B
