import s04_1240_2_integral_chart_self_flat_data
import s04_1240_2_domain_self_flat_descent
import s04_1240_2_hilbert_finite_multiplication
import s04_1240_2_kernel_pair_unramified
import s04_1240_2_finite_connected_fiber_surjective
import s04_1240_2_ff_effective
import s04_1240_1_smooth_component_open_cover

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace Q473.FF1240

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

private theorem flat_integral_target {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [IsFinite f] [Surjective f]
    (h : AlgebraicGeometry.Flat (pullback.fst f f)) : AlgebraicGeometry.Flat f := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @AlgebraicGeometry.Flat) Y.affineCover]
  intro j
  let i := Y.affineCover.f j
  let g := pullback.snd f i
  change AlgebraicGeometry.Flat g
  apply AlgebraicGeometry.Flat.of_stalkMap g
  intro x
  haveI : Nonempty (Y.affineCover.X j) := ⟨g x⟩
  haveI : AlgebraicGeometry.IsIntegral (Y.affineCover.X j) := isIntegral_of_isOpenImmersion i
  letI : Algebra Γ(Y.affineCover.X j, ⊤) Γ(pullback f i, ⊤) := g.appTop.hom.toAlgebra
  obtain ⟨hinj, hfin, ht, lift⟩ := integral_chart_self_flat_data f i h
  haveI : Module.Finite Γ(Y.affineCover.X j, ⊤) Γ(pullback f i, ⊤) := hfin
  haveI : Module.Flat Γ(pullback f i, ⊤)
      (Γ(pullback f i, ⊤) ⊗[Γ(Y.affineCover.X j, ⊤)] Γ(pullback f i, ⊤)) := ht
  haveI : AlgebraicGeometry.Flat g :=
    lift (domain_self_flat_descent Γ(Y.affineCover.X j, ⊤) Γ(pullback f i, ⊤) hinj)
  exact AlgebraicGeometry.Flat.stalkMap g x

private theorem flat_smooth_affine_target {K : Type} [Field K]
    {X Y : Scheme.{0}} [IsAffine Y] (π : Y ⟶ Spec (CommRingCat.of K)) [Smooth π]
    (f : X ⟶ Y) [IsFinite f] [Surjective f]
    (h : AlgebraicGeometry.Flat (pullback.fst f f)) : AlgebraicGeometry.Flat f := by
  obtain ⟨C, hC, _⟩ := Q473.Smooth1240.integral_component_cover π
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @AlgebraicGeometry.Flat) C]
  intro j
  haveI : AlgebraicGeometry.IsIntegral (C.X j) := hC j
  obtain ⟨hf, hs, hp⟩ := finite_surjective_self_flat_pullback_1240 f (C.f j) h
  exact flat_integral_target (pullback.snd f (C.f j)) hp

theorem flat_smooth_target {K : Type} [Field K]
    {X Y : Scheme.{0}} (π : Y ⟶ Spec (CommRingCat.of K)) [Smooth π]
    (f : X ⟶ Y) [IsFinite f] [Surjective f]
    (h : AlgebraicGeometry.Flat (pullback.fst f f)) : AlgebraicGeometry.Flat f := by
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @AlgebraicGeometry.Flat) Y.affineCover]
  intro j
  let i := Y.affineCover.f j
  obtain ⟨hf, hs, hp⟩ := finite_surjective_self_flat_pullback_1240 f i h
  exact flat_smooth_affine_target (i ≫ π) (pullback.snd f i) hp

end Q473.FF1240

namespace Q473.LocalLaws1240.Torsion

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {K : Type} [Field K] {A S : Scheme.{0}} {p : A ⟶ S}

noncomputable def overMultiplication (G : Ops p) (N : ℕ) : Over.mk p ⟶ Over.mk p :=
  Over.homMk (m G N)
    (Q473Plus.Effect.Payload.HilbertGroup.multiplication G.M G.hM G.e G.he (2*N)).property

theorem hilbert_faithfully_flat (π : S ⟶ Spec (CommRingCat.of K)) [Smooth π]
    [IsProper p] [Smooth p] [GeometricallyConnected p]
    (G : Ops p) (N : ℕ) (laws : ∀ (T : Scheme.{0}) (t : T ⟶ S), Laws G t)
    [IsFinite (pullback.snd (m G N) G.e)] [Etale (pullback.snd (m G N) G.e)] :
    Surjective (m G N) ∧ IsFinite (m G N) ∧ AlgebraicGeometry.Flat (m G N) ∧
      Etale (m G N) ∧ EffectiveEpi (overMultiplication G N) ∧
      Epi (prod.map (overMultiplication G N) (overMultiplication G N)) := by
  have hm : m G N ≫ p = p :=
    (Q473Plus.Effect.Payload.HilbertGroup.multiplication G.M G.hM G.e G.he (2*N)).property
  haveI hf : IsFinite (m G N) := finite_multiplication G N laws
  haveI hs : Surjective (m G N) :=
    Q473.FiniteConnected1240.finite_connected_fiber_surjective p (m G N) hm
  haveI : Etale (pullback.fst (m G N) (m G N)) := (finite_etale_first G N laws).2
  haveI hflat : AlgebraicGeometry.Flat (m G N) :=
    Q473.FF1240.flat_smooth_target (p ≫ π) (m G N) inferInstance
  haveI : IsLocallyNoetherian A := LocallyOfFiniteType.isLocallyNoetherian (p ≫ π)
  haveI hfp : LocallyOfFinitePresentation (m G N) := inferInstance
  have he : Etale (m G N) := Etale.iff_flat_and_formallyUnramified.mpr
    ⟨hflat, (Q473.KernelPair1240.unramified_of_etale_fst (m G N)).2, hfp⟩
  let q := overMultiplication G N
  haveI : IsFinite q.left := hf
  haveI : AlgebraicGeometry.Flat q.left := hflat
  haveI : Surjective q.left := hs
  haveI : LocallyOfFinitePresentation q.left := hfp
  exact ⟨hs, hf, hflat, he, Q473.FF1240.descent q⟩

end Q473.LocalLaws1240.Torsion

#print axioms Q473.LocalLaws1240.Torsion.hilbert_faithfully_flat
