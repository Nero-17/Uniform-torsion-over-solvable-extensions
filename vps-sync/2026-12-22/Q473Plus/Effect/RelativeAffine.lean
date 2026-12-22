import Q473Plus.Effect.RelativeTensor
open scoped TensorProduct
namespace Q473Plus.Effect.RelativeConstants
variable (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
theorem relative_domain :
    IsDomain (L ⊗[algebraicClosure K L] AlgebraicClosure (algebraicClosure K L)) := by
  apply Q473Plus.Dominance.relative_tensor
  intro x hx
  have h : x ∈ algebraicClosure (algebraicClosure K L) L := mem_algebraicClosure_iff.mpr hx
  rw [algebraicClosure.algebraicClosure_eq_bot] at h
  exact IntermediateField.mem_bot.mp h
#print axioms relative_domain
theorem transfer_domain {C E A D : Type} [Field C] [Field E] [Algebra C E]
    [CommRing A] [Algebra C A] [Field D] [Algebra C D]
    [IsDomain (E ⊗[C] D)] (i : A →ₐ[C] E) (hi : Function.Injective i) :
    IsDomain (A ⊗[C] D) := by
  let g := AlgHom.id C D
  apply Function.Injective.isDomain (Algebra.TensorProduct.map i g)
  exact TensorProduct.map_injective_of_flat_flat i.toLinearMap g.toLinearMap hi
    (fun _ _ h => h)

theorem relative_affine (A : Type) [CommRing A] [Algebra (algebraicClosure K L) A]
    (i : A →ₐ[algebraicClosure K L] L) (hi : Function.Injective i) :
    IsDomain (A ⊗[algebraicClosure K L] AlgebraicClosure (algebraicClosure K L)) := by
  have := relative_domain K L
  exact transfer_domain i hi
#print axioms relative_affine
end Q473Plus.Effect.RelativeConstants
