import Mathlib

namespace Q473Plus.Cad

theorem idem_surj {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Module.Finite R V] (J : Ideal R) (hJ : J ≤ Ideal.jacobson ⊥)
    (f : V →ₗ[R] V) (hf : ∀ v, f v - v ∈ J • (⊤ : Submodule R V)) :
    Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  have h : (⊤ : Submodule R V) ≤ f.range ⊔ J • (⊤ : Submodule R V) := by
    intro v _
    refine Submodule.mem_sup.mpr ⟨f v, ⟨v, rfl⟩, -(f v - v), ?_, ?_⟩
    · exact Submodule.neg_mem _ (hf v)
    · abel
  exact top_unique
    (Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hJ h)

end Q473Plus.Cad
