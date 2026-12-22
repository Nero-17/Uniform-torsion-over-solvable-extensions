import Mathlib
open TensorProduct
namespace Q473Plus.Cad
variable {K k R X : Type} [Field K] [Field k] [Algebra K k] [CommRing R] [Algebra K R]
theorem tensor_basis_sum {ι : Type} (b : Module.Basis ι K k) (z : k ⊗[K] R) :
    ∃ (s : Finset ι) (r : ι → R), z = ∑ i ∈ s, b i ⊗ₜ[K] r i := by
  classical
  obtain ⟨n,a,c,h⟩ := TensorProduct.exists_sum_tmul_eq z
  let S := Finset.univ.biUnion fun j => (b.repr (a j)).support
  have decomp (j : Fin n) : ∑ i ∈ S, b.repr (a j) i • b i = a j := by
    have hsub : (b.repr (a j)).support ⊆ S := fun i hi =>
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩
    rw [← Finset.sum_subset hsub (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi,zero_smul])]
    exact b.linearCombination_repr (a j)
  refine ⟨S,fun i => ∑ j, b.repr (a j) i • c j,?_⟩
  rw [h]
  simp only [TensorProduct.tmul_sum]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, decomp]

theorem rational_density (e : X → R →ₐ[K] K) (sep : ∀ r, (∀ x, e x r = 0) → r = 0)
    (v : X → k ⊗[K] R →ₐ[k] k)
    (compat : ∀ x a r, v x (a ⊗ₜ[K] r) = e x r • a)
    (z : k ⊗[K] R) (hz : ∀ x, v x z = 0) : z = 0 := by
  let b := Module.Free.chooseBasis K k
  obtain ⟨s,r,h⟩ := tensor_basis_sum b z
  rw [h]
  refine Finset.sum_eq_zero fun i hi => ?_
  have eq : r i = 0 := by
    apply sep
    intro x
    have hx := hz x
    rw [h,map_sum] at hx
    simp only [compat] at hx
    exact linearIndependent_iff'.mp b.linearIndependent s (fun j => e x (r j)) hx i hi
  rw [eq,TensorProduct.tmul_zero]
end Q473Plus.Cad
open TensorProduct
namespace Q473Plus.Cad
variable {K k R X : Type} [Field K] [Field k] [Algebra K k] [CommRing R] [Algebra K R]
theorem rational_nonvanishing (e : X → R →ₐ[K] K)
    (v : X → k ⊗[K] R →ₐ[k] k)
    (compat : ∀ x a r, v x (a ⊗ₜ[K] r) = e x r • a)
    (z : k ⊗[K] R) (hz : z ≠ 0) :
    ∃ r : R, r ≠ 0 ∧ ∀ x, e x r ≠ 0 → v x z ≠ 0 := by
  let b := Module.Free.chooseBasis K k
  obtain ⟨s,r,h⟩ := tensor_basis_sum b z
  have hn : ∃ i ∈ s, r i ≠ 0 := by
    by_contra! h'
    apply hz
    rw [h]
    exact Finset.sum_eq_zero fun i hi => by rw [h' i hi,TensorProduct.tmul_zero]
  obtain ⟨i,hi,hn⟩ := hn
  refine ⟨r i,hn,?_⟩
  intro x hx hzero
  rw [h,map_sum] at hzero
  simp only [compat] at hzero
  exact hx (linearIndependent_iff'.mp b.linearIndependent s (fun j => e x (r j)) hzero i hi)

theorem rational_geometric_domain [IsDomain R]
    (e : X → R →ₐ[K] K) (sep : ∀ r, (∀ x, e x r = 0) → r = 0)
    (v : X → k ⊗[K] R →ₐ[k] k)
    (compat : ∀ x a r, v x (a ⊗ₜ[K] r) = e x r • a) :
    IsDomain (k ⊗[K] R) := by
  have ne : Nonempty X := by
    by_contra! h
    exact one_ne_zero (sep 1 (fun x => isEmptyElim x))
  let : Nontrivial (k ⊗[K] R) := (v ne.some).domain_nontrivial
  let : NoZeroDivisors (k ⊗[K] R) := by
    constructor
    intro z w eq
    by_contra! h
    obtain ⟨r,nr,hr⟩ := rational_nonvanishing e v compat z h.1
    obtain ⟨s,ns,hs⟩ := rational_nonvanishing e v compat w h.2
    apply mul_ne_zero nr ns
    apply sep
    intro x
    rw [map_mul]
    by_contra hn
    have hv := congrArg (v x) eq
    rw [map_mul,map_zero] at hv
    exact mul_ne_zero (hr x (left_ne_zero_of_mul hn)) (hs x (right_ne_zero_of_mul hn)) hv
  exact NoZeroDivisors.to_isDomain _
end Q473Plus.Cad
namespace Q473Plus.Cad
variable {K k R X : Type} [Field K] [Field k] [Algebra K k] [CommRing R] [Algebra K R]
noncomputable def scalarEvaluation (e : R →ₐ[K] K) : k ⊗[K] R →ₐ[k] k :=
  Algebra.TensorProduct.lift (AlgHom.id k k) ((Algebra.ofId K k).comp e) (fun _ _ => Commute.all _ _)
theorem scalarEvaluation_tmul (e : R →ₐ[K] K) (a : k) (r : R) :
    scalarEvaluation e (a ⊗ₜ[K] r) = e r • a := by
  change a * algebraMap K k (e r) = e r • a
  rw [mul_comm,Algebra.smul_def]
theorem geometrically_integral_of_rational_density [IsDomain R]
    (e : X → R →ₐ[K] K) (sep : ∀ r, (∀ x, e x r = 0) → r = 0) :
    IsDomain (k ⊗[K] R) :=
  rational_geometric_domain e sep (fun x => scalarEvaluation (e x)) (fun x => scalarEvaluation_tmul (e x))
end Q473Plus.Cad
