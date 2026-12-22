import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.Defs

namespace Q473Plus.Effect.Degree
open Polynomial

variable {K R S ι : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

theorem algebra_naturality (φ : R →ₐ[K] S) (f : Polynomial K) (hf : f.Monic)
    (p : ι → Polynomial R) (F : MvPolynomial ι K) :
    ((MvPolynomial.aeval p F) %ₘ f.map (algebraMap K R)).map φ.toRingHom =
      (MvPolynomial.aeval (fun i => (p i).map φ.toRingHom) F) %ₘ f.map (algebraMap K S) := by
  have h : φ.toRingHom.comp (algebraMap K R) = algebraMap K S :=
    RingHom.ext fun x => φ.commutes x
  rw [Polynomial.map_modByMonic φ.toRingHom (hf.map (algebraMap K R)),
    Polynomial.map_map, h]
  exact congrArg (fun g : Polynomial S => g %ₘ f.map (algebraMap K S))
    (MvPolynomial.comp_aeval_apply p (Polynomial.mapAlgHom φ) F)

end Q473Plus.Effect.Degree

