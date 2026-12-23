import s09_2267_tensor_repr
import s09_2267_reptrace

namespace Q473.CE74.Tensor2267
open scoped TensorProduct

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]

theorem closed_split {O : Type*} [CommRing O] [IsDomain O]
    (Ω : Type*) [Field Ω] [IsAlgClosed Ω] [Algebra O Ω] [FaithfulSMul O Ω]
    (R : Subalgebra O (Matrix ι ι O)) (b : Module.Basis J O R)
    (h : (gram (fun i => (b i).val)).det ≠ 0) :
    ∃ (n : ℕ) (d : Fin n → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty ((Ω ⊗[O] R) ≃ₐ[Ω] Π i, Matrix (Fin (d i)) (Fin (d i)) Ω) := by
  obtain ⟨ρ, _, hinj, _, hdet⟩ := tensor_repr Ω R b h
  let e := AlgEquiv.ofInjective ρ hinj
  let c : Module.Basis J Ω ρ.range := (b.baseChange Ω).map e.toLinearEquiv
  have hc (i : J) : (c i).val = ρ (1 ⊗ₜ[O] b i) := by
    unfold c
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    rfl
  have hd : (gram (fun i => (c i).val)).det ≠ 0 := by
    simp only [hc]
    exact hdet
  haveI : IsSemisimpleRing ρ.range := Q473.RepTrace2267.semisimple ρ.range c hd
  obtain ⟨n, d, hn, ⟨φ⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed Ω ρ.range
  exact ⟨n, d, hn, ⟨e.trans φ⟩⟩

end Q473.CE74.Tensor2267
#print axioms Q473.CE74.Tensor2267.closed_split
