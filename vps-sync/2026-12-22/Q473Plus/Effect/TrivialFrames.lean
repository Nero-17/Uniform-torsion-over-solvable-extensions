import Q473Plus.Effect.FrameRank
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K S J : Type} [Field K] [Field S] [Algebra K S]
  (A : J → Subalgebra K S) (h t : J → Sˣ)
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]

theorem trivial_frames (p : X) (hp : ∀ i, p ∈ tupleOpen A j i)
    (e : X.presheaf.stalk p ≃+* S) (d : ℤ × ℤ) (cover : iSup (tupleOpen A j) = ⊤)
    (M : X.Modules) (f : ∀ i, SheafOfModules.over M (tupleOpen A j i) ≅ SheafOfModules.unit _)
    (v : stalkSpace M p ≃ₗ[X.presheaf.stalk p] X.presheaf.stalk p)
    (norm : ∀ i, e (v (M.presheaf.germ _ p (hp i)
      (frameOfIso M (tupleOpen A j i) (f i)))) * chartFactor h t d i = 1) :
    isLineModule M ∧ ∃ B : TupleFrames A h t j p hp e d, B.M = M := by
  refine normalized_frames A h t j p hp e d cover M f v norm ?_ ?_
  · intro F _ x
    obtain ⟨i,g⟩ := point_chart _ cover x
    exact frame_rank M _ (f i) x g
  · intro F _ x i g
    exact frame_nonzero M _ (f i) x g
end
end Q473Plus.Effect.Payload
