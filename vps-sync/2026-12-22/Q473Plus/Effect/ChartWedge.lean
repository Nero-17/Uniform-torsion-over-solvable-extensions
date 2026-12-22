import Q473Plus.Effect.PresentationAtlas
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Determinant
namespace Q473Plus.Effect.Payload
open Module exteriorPower
noncomputable section
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}

def wedgeFrame (b : Basis (Fin n) R M) : R ≃ₗ[R] ⋀[R]^n M := by
  let f := (LinearMap.id : R →ₗ[R] R).smulRight (ιMulti R n b)
  let g := alternatingMapLinearEquiv b.det
  have h : f.comp g = LinearMap.id := by
    apply exteriorPower.linearMap_ext
    refine b.ext_alternating fun i hi => ?_
    let σ := Equiv.ofBijective i (Finite.injective_iff_bijective.mp hi)
    change f (g (ιMulti R n (b ∘ σ))) = ιMulti R n (b ∘ σ)
    rw [AlternatingMap.map_perm, Units.smul_def, map_zsmul, map_zsmul]
    simp [f,g,Basis.det_self]
  exact LinearEquiv.ofLinearMap f g h (by ext; simp [f,g,Basis.det_self])

theorem wedgeFrame_one (b : Basis (Fin n) R M) :
    wedgeFrame b 1 = ιMulti R n b := by
  change (1:R) • ιMulti R n b = _
  rw [one_smul]

theorem wedgeFrame_change (b c : Basis (Fin n) R M) :
    ιMulti R n c = b.det c • ιMulti R n b := by
  apply (wedgeFrame b).symm.injective
  rw [map_smul]
  change alternatingMapLinearEquiv b.det (ιMulti R n c) =
    b.det c • alternatingMapLinearEquiv b.det (ιMulti R n b)
  simp [Basis.det_self]

variable {K ι σ : Type} [Field K] [Algebra K R] [Finite σ]
  (P : Algebra.SubmersivePresentation K R ι σ)
  (e : ((Set.range P.map)ᶜ : Set ι) ≃ Fin n)

def chartDifferentials : Basis (Fin n) R (KaehlerDifferential K R) :=
  P.basisKaehler.reindex e

theorem chartDifferentials_apply (i : Fin n) :
    chartDifferentials P e i = KaehlerDifferential.D K R (P.val (e.symm i)) := by
  simp [chartDifferentials]

theorem chartWedge_generator :
    wedgeFrame (chartDifferentials P e) 1 =
      ιMulti R n (fun i => KaehlerDifferential.D K R (P.val (e.symm i))) := by
  rw [wedgeFrame_one]
  exact congrArg (ιMulti R n) (funext (chartDifferentials_apply P e))
end
end Q473Plus.Effect.Payload

