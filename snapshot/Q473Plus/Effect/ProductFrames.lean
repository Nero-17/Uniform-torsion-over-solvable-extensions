import Q473Plus.Effect.TensorLaws
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K S J : Type} [Field K] [Field S] [Algebra K S]
  (A : J → Subalgebra K S) (h t : J → Sˣ)
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]
  {p : X} {hp : ∀ i, p ∈ tupleOpen A j i} {e : X.presheaf.stalk p ≃+* S}

def product_frames {d d' : ℤ × ℤ}
    (P : TupleFrames A h t j p hp e d) (Q : TupleFrames A h t j p hp e d')
    (f : ∀ i, SheafOfModules.over P.M (tupleOpen A j i) ≅ SheafOfModules.unit _)
    (g : ∀ i, SheafOfModules.over Q.M (tupleOpen A j i) ≅ SheafOfModules.unit _)
    (hf : ∀ i, P.u i = frameOfIso P.M _ (f i))
    (hg : ∀ i, Q.u i = frameOfIso Q.M _ (g i))
    (cover : iSup (tupleOpen A j) = ⊤) :
    TupleFrames A h t j p hp e (d + d') where
  M := tensorLine P.M Q.M
  u i := lineProduct P.M Q.M _ (P.u i) (Q.u i)
  transition i k := P.transition i k * Q.transition i k
  ratio i k := by
    rw [map_mul,map_mul,factor_add,factor_add,mul_mul_mul_comm,P.ratio,Q.ratio]
  frame i k := by
    rw [product_res,product_res,P.frame,Q.frame,product_smul]
  localFrame i := by
    rw [hf,hg,← tensor_frame]
    exact iso_local_frame _ _ _
  rank F _ x := by
    obtain ⟨i,hi⟩ := point_chart _ cover x
    exact frame_rank _ _ (tensorTriv P.M Q.M _ (f i) (g i)) x hi
  basis F _ x i hi := by
    rw [hf,hg,← tensor_frame]
    exact frame_nonzero _ _ _ _ _
end
end Q473Plus.Effect.Payload
