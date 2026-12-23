import Mathlib

open Module TensorProduct IsLocalRing

namespace Q473.LocalFlatDescent

variable (R C M : Type*) [CommRing R] [CommRing C] [Algebra R C]
    [IsLocalRing R] [IsLocalRing C] [IsLocalHom (algebraMap R C)]
    [AddCommGroup M] [Module R M] [Module.Finite R M]

local notation "k" => ResidueField R
local notation "L" => ResidueField C

set_option backward.isDefEq.respectTransparency false in
theorem free_and_flat (hinj : Function.Injective (algebraMap R C))
    [Module.Flat C (C ⊗[R] M)] : Module.Free R M ∧ Module.Flat R M := by
  let w := Free.chooseBasis k (k ⊗[R] M)
  obtain ⟨v, hv⟩ := (TensorProduct.mk_surjective R M k
    Ideal.Quotient.mk_surjective).comp_left w
  have hv' : ∀ i, (1 : k) ⊗ₜ[R] v i = w i := congrFun hv
  let u := TensorProduct.mk R C M 1 ∘ v
  let e := (AlgebraTensorModule.cancelBaseChange R k L L M).trans
    (AlgebraTensorModule.cancelBaseChange R C L L M).symm
  have he : TensorProduct.mk C L (C ⊗[R] M) 1 ∘ u =
      ⇑((w.baseChange L).map e) := by
    funext i
    simp only [Function.comp_apply, u, TensorProduct.mk_apply, Basis.map_apply,
      Basis.baseChange_apply, ← hv' i, e, LinearEquiv.trans_apply,
      AlgebraTensorModule.cancelBaseChange_tmul, one_smul,
      AlgebraTensorModule.cancelBaseChange_symm_tmul]
  have hu : LinearIndependent C u := by
    apply IsLocalRing.linearIndependent_of_flat
    rw [he]
    exact ((w.baseChange L).map e).linearIndependent
  have hsm : Function.Injective (fun r : R => r • (1 : C)) := by
    simpa only [Algebra.smul_def, mul_one] using hinj
  have hR : LinearIndependent R u := LinearIndependent.restrict_scalars hsm hu
  have hli : LinearIndependent R v :=
    LinearIndependent.of_comp (TensorProduct.mk R C M 1) hR
  haveI : Module.Free R M := Module.Free.of_basis
    (Basis.mk hli (IsLocalRing.span_eq_top_of_tmul_eq_basis v w hv').ge)
  exact ⟨inferInstance, inferInstance⟩

end Q473.LocalFlatDescent
