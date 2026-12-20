import HilbertAffineCoordinates
import HilbertCoordinateLift

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry MvPolynomial

variable {K : Type} [Field K] {X : Scheme.{0}}

def hilbertKernelEquations (K : Type) [Field K] {A : Type} [CommRing A] [Algebra K A]
    {n : ℕ} (x : Fin n → A) {L : Type} [Field L] [Algebra K L] (z : Fin n → L) : Prop :=
  ∀ f ∈ RingHom.ker (aeval (R := K) x), aeval (R := K) z f = 0

theorem hilbert_affine_sum (U : X.OpenCover.{0}) [Fintype U.I₀]
    (p : X ⟶ Spec (.of K)) (L : Type) [Field L] [Algebra K L]
    (A : U.I₀ → Type) [∀ i, CommRing (A i)] [∀ i, Algebra K (A i)]
    (j : ∀ i, U.X i ⟶ Spec (.of (A i))) [∀ i, Mono (j i)]
    (base : ∀ i, j i ≫ Spec.map (CommRingCat.ofHom (algebraMap K (A i))) = U.f i ≫ p)
    (n : U.I₀ → ℕ) (x : ∀ i, Fin (n i) → A i)
    (full : ∀ i, Algebra.adjoin K (Set.range (x i)) = ⊤)
    (bound : U.I₀ → ℕ)
    (count : ∀ i, Finite {z : Fin (n i) → L // hilbertKernelEquations K (x i) z} ∧
      Nat.card {z : Fin (n i) → L // hilbertKernelEquations K (x i) z} ≤ bound i) :
    Finite (markedPoints p L) ∧ Nat.card (markedPoints p L) ≤ ∑ i, bound i := by
  classical
  have charts := fun i => hilbert_affine_coordinates (L := L)
    (U.f i ≫ p) (j i) (base i) (x i) (full i)
  let E := fun i => Classical.choose (charts i)
  exact hilbert_coordinate_bound U p L (C := fun i => Fin (n i) → L)
    (fun i => hilbertKernelEquations K (x i)) (fun i => (E i).toFun)
    (fun i => (E i).injective) (fun i => (Classical.choose_spec (charts i)).2)
    bound count

end Q473Plus.Effect.Payload
