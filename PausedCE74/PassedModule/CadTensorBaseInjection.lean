import CadTensorFixedRing

open scoped TensorProduct
namespace Q473Plus.Cad

theorem tensor_base_injective2970 {K L A : Type*}
    [Field K] [Field L] [Algebra K L] [CommRing A] [Algebra K A] :
    Function.Injective (fun a : A => a ⊗ₜ[K] (1 : L)) := by
  let b := Module.Free.chooseBasis K A
  intro a a' h
  apply b.repr.injective
  apply Finsupp.ext
  intro j
  apply (algebraMap K L).injective
  have he := congrArg (tensorCoord2970 (L := L) b j) h
  simpa only [tensorCoord_tmul2970, Algebra.smul_def, mul_one] using he

end Q473Plus.Cad
