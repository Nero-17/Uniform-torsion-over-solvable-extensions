import Mathlib
open scoped TensorProduct
namespace Q473.CE74.AffineDensity2915

variable {K L A ι P : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [Fintype ι]

def evaluate (p : A →ₐ[K] K) : L ⊗[K] A →ₗ[K] L :=
  (TensorProduct.rid K L).toLinearMap.comp
    (TensorProduct.map (LinearMap.id : L →ₗ[K] L) p.toLinearMap)

theorem expansion (b : Module.Basis ι K L) (z : L ⊗[K] A) :
    ∃ a : ι → A, z = ∑ i, b i ⊗ₜ[K] a i := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | tmul l x =>
    refine ⟨fun i => b.repr l i • x, ?_⟩
    calc
      l ⊗ₜ[K] x = (∑ i, b.repr l i • b i) ⊗ₜ[K] x := by rw [b.sum_repr]
      _ = _ := by simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul]
  | add x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨c, rfl⟩ := hy
    exact ⟨fun i => a i + c i, by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩

theorem dense_after_extension (b : Module.Basis ι K L) (p : P → A →ₐ[K] K)
    (dense : ∀ a : A, (∀ x, p x a = 0) → a = 0)
    (z : L ⊗[K] A) (vanish : ∀ x, evaluate (L := L) (p x) z = 0) :
    z = 0 := by
  classical
  obtain ⟨a, rfl⟩ := expansion b z
  have ha (i : ι) : a i = 0 := by
    apply dense
    intro x
    have he : (∑ j, p x (a j) • b j) = 0 := by
      simpa [evaluate] using vanish x
    have h := congrArg (b.coord i) he
    simpa [map_smul, Module.Basis.coord_apply, Finsupp.single_apply] using h
  simp [ha]

end Q473.CE74.AffineDensity2915
