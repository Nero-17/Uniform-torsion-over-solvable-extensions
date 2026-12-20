import Mathlib
open TensorProduct Set
namespace Q473Plus.Cad
theorem tensor_span {K k T S : Type} [Field K] [Field k] [Algebra K k]
    [CommRing T] [Algebra K T] [CommRing S] [Algebra K S] [Algebra k S] [IsScalarTower K k S]
    (f : T →ₐ[K] S) (q : k ⊗[K] T →ₐ[k] S) (sur : Function.Surjective q)
    (compatible : ∀ t, q (1 ⊗ₜ[K] t) = f t) :
    Algebra.adjoin k (Set.range f) = ⊤ := by
  let U := Algebra.adjoin k (Set.range f)
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨x,rfl⟩ := sur z
  change q x ∈ U
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact U.add_mem hx hy
  | tmul a b =>
    have e : a ⊗ₜ[K] b = a • (1 ⊗ₜ[K] b) := by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]
    rw [e,map_smul,compatible]
    exact U.smul_mem (Algebra.subset_adjoin (Set.mem_range_self b)) a
end Q473Plus.Cad
