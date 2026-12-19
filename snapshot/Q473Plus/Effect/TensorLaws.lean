import Q473Plus.Effect.TensorFrame
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry MonoidalCategory Opposite
noncomputable section
variable {X : Scheme.{0}} (M N : X.Modules) {U V : X.Opens}

theorem product_res (i : V ≤ U) (s : Γ(M,U)) (t : Γ(N,U)) :
    (tensorLine M N).presheaf.map (homOfLE i).op (lineProduct M N U s t) =
      lineProduct M N V (M.presheaf.map (homOfLE i).op s)
        (N.presheaf.map (homOfLE i).op t) := by
  let a := (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (rawTensor M N)
  exact (ConcreteCategory.congr_hom (a.naturality (homOfLE i).op)
    (TensorProduct.tmul (Γ(X,U)) s t)).symm

theorem product_smul (a b : Γ(X,U)) (s : Γ(M,U)) (t : Γ(N,U)) :
    lineProduct M N U (a • s) (b • t) = (a*b) • lineProduct M N U s t := by
  let q := ((PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).unit.app
    (rawTensor M N)).app (op U)
  have h : TensorProduct.tmul (Γ(X,U)) (a • s) (b • t) =
      (a*b) • TensorProduct.tmul (Γ(X,U)) s t := by
    rw [TensorProduct.tmul_smul,← TensorProduct.smul_tmul',smul_smul,mul_comm b a]
  unfold lineProduct
  erw [h]
  exact q.hom.map_smul _ _
end
end Q473Plus.Effect.Payload
