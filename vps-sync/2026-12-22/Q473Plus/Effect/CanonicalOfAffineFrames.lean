import Q473Plus.Effect.AffineFrameGlue
import Q473Plus.Effect.LocalFrameBijective
import Q473Plus.Effect.AffineStalkBasis
import Q473Plus.Effect.AlternatingScalar
import Q473Plus.Effect.RelativeForms
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Module
variable {X : Scheme.{0}} [X.IsSeparated] {K : Type} [Field K]
    (π : X ⟶ Spec (CommRingCat.of K)) {n : ℕ}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
theorem canonical_of_affine_frames (dim : topologicalKrullDim X = n)
    (frames : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
      ∃ s : Fin n → Γ(relativeForms π,U), ∀ (W : X.Opens) (h : W ≤ U), IsAffineOpen W →
      ∃ b : Basis (Fin n) Γ(X,W) Γ(relativeForms π,W), ∀ i,
        b i = (relativeForms π).presheaf.map (homOfLE h).op (s i))
    (L : X.Modules) (w : AlternatingSections (relativeForms π) L n)
    (hw : ∀ (N : X.Modules) (b : AlternatingSections (relativeForms π) N n),
      ∃! h : L ⟶ N, ∀ U v, h.app U (w.value U v) = b.value U v) :
    fixedCanonical π L := by
  refine ⟨?_,n,relativeForms π,dim,⟨relativeD π,relativeD_bijective π⟩,?_,w,hw⟩
  · intro x
    obtain ⟨U,hx,_,s,basis⟩ := frames x
    choose b hb using affine_frame_glue (relativeForms π) U s basis
    exact ⟨U,hx,local_frame_of_bijective L U (w.value U s)
      (alternating_scalar_bijective w hw U s b hb)⟩
  · intro x
    obtain ⟨U,hx,_,s,basis⟩ := frames x
    exact ⟨U,hx,s,affine_stalk_basis (relativeForms π) s basis⟩
end Q473Plus.Effect.Payload
