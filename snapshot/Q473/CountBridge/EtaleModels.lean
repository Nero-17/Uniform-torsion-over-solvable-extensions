import Q473.CountBridge.RootEtale
import Q473.CountBridge.Uniform
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

open AlgebraicGeometry CategoryTheory

namespace Q473.CountBridge

universe u

variable {k : Type u} [Field k] {Y : Scheme.{u}}

theorem parameterRing_finiteType (k : Type u) [Field k] (e : ℕ) :
    Algebra.FiniteType k (ParameterRing k e) := by
  unfold ParameterRing
  infer_instance

/-- Representability and eligibility for finite étale covers of an integral
affine scheme of finite type over the ground field. The covering algebra is
finite free of the specified rank. -/
def HasAffineEtaleWeilModels (y : Y ⟶ ptSpec k) (D : ℕ)
    (admissible : Problem k → Prop) : Prop :=
  ∀ e : ℕ, 0 < e → e ≤ D →
    ∀ (R A : Type u) [CommRing R] [CommRing A] [Algebra k R] [Algebra R A]
      [Algebra.FiniteType k R] [IsDomain R] [Module.Finite R A] [Module.Free R A],
      Module.finrank R A = e → IsFinite (Spec.algebraMap R A) →
      Etale (Spec.algebraMap R A) →
      ∃ (W : Scheme.{u}) (w : W ⟶ Spec (CommRingCat.of R)),
        Nonempty (WeilRepresentation (Spec.algebraMap R A) (Spec.algebraMap k R) y w) ∧
        admissible (onParameters w (Spec.algebraMap k R) Set.univ) ∧
        ∃ r d : ℕ, (onParameters w (Spec.algebraMap k R) Set.univ).rankBelow r d

theorem HasAffineEtaleWeilModels.eligible [CharZero k] {y : Y ⟶ ptSpec k} {D : ℕ}
    {admissible : Problem k → Prop} (H : HasAffineEtaleWeilModels y D admissible) :
    HasEligibleWeilModels y D admissible := by
  intro e he hd
  have := parameterRing_finiteType k e
  have := parameterRing_isDomain k he
  have := rootRing_finite k e
  have := rootRing_free k e
  exact H e he hd (ParameterRing k e) (RootRing k e) (rootRing_rank k he)
    (rootCover_finite k e) (rootCover_etale k e)

end Q473.CountBridge
