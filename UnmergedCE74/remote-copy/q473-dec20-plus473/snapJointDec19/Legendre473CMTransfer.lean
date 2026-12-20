import Legendre473CMNonScalar
import Q473.Division.Retraction
import Q473.DepthBridge.GroundRepresented

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.Division
  Q473.DepthBridge Q473.ModelBridge

namespace Q473Plus.Lie

theorem legendre473_cm_transfer {K : Type} [Field K] {A : AbelianVariety K}
    (hs : PoincareSplitting A) (B : AbelianVariety (AlgebraicClosure K))
    (hB : SimpleCM B)
    (f : B.sections (CMBasePoint (AlgebraicClosure K)) →+ A.Points)
    (hrep : RepresentedHom B A (geometricSpec K).hom f) (hf : f ≠ 0) :
    ∃ a : AddMonoid.End A.Points, a ∈ geometricEndRing A ∧
      ∀ m : ℤ, a ≠ m • (1 : AddMonoid.End A.Points) := by
  obtain ⟨n, s, hn, hs₁, hs₂⟩ := hs B f hB hrep hf
  obtain ⟨e, he, hns⟩ := legendre473_cm_nonscalar B hB
  obtain ⟨u, hu⟩ := exists_groundMap e he
  let t : GeometricSplittingMaps A B := {
    forward := fun T p => (s.forward T p).comp (u.app (splittingTest p))
    backward := s.backward
    forward_natural := by
      intro S T v p x
      change s.forward S (v ≫ p) (u.app _ (B.restrict (splittingPullback v p) x)) =
        A.restrict v (s.forward T p (u.app _ x))
      rw [u.natural, s.forward_natural]
    backward_natural := s.backward_natural }
  refine ⟨_, t.comp_mem, ?_⟩
  intro m hm
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  apply hns ((n : ℤ) * n) (m * n) (mul_ne_zero hn' hn')
  rw [← smul_smul, ← smul_smul]
  apply AddMonoidHom.ext
  intro x
  have h := DFunLike.congr_fun hm (f x)
  change s.forward (geometricSpec K) (𝟙 _)
    (u.app (CMBasePoint (AlgebraicClosure K))
      (s.backward (geometricSpec K) (𝟙 _) (f x))) = m • f x at h
  rw [hs₁, hu, hs₂] at h
  have h' : f (e (n • x)) = m • f x := h
  let r : A.Points →+ B.sections (CMBasePoint (AlgebraicClosure K)) :=
    s.backward (geometricSpec K) (𝟙 _)
  have hr (y) : r (f y) = n • y := hs₂ y
  have hh : n • (n • e x) = m • (n • x) := by
    calc
      n • (n • e x) = n • e (n • x) := congrArg (fun y => n • y) (map_nsmul e n x).symm
      _ = r (f (e (n • x))) := (hr _).symm
      _ = r (m • f x) := congrArg r h'
      _ = m • r (f x) := map_zsmul r m (f x)
      _ = m • (n • x) := congrArg (fun y => m • y) (hr x)
  change (n : ℤ) • ((n : ℤ) • e x) = m • ((n : ℤ) • x)
  simpa only [natCast_zsmul] using hh

end Q473Plus.Lie
