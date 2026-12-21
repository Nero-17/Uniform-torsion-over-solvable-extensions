import Kummer473MarkedMinimal
import Kummer473LocalizedMinimal

namespace Q473.Kummer473

open Polynomial

theorem markedLocalizedModel473 {T ι : Type} [TopologicalSpace T] [Finite ι]
    (C : ι → Set T) (hc : ∀ i, IsClosed (C i))
    (hcov : ∀ x, ∃ i, x ∈ C i)
    {A : Type} [CommRing A] [IsDomain A]
    (M : T → Submonoid A[X]) (hm : ∀ z, ∀ m : M z, constantCoeff (m : A[X]) ≠ 0)
    (B : T → Type) [∀ z, CommRing (B z)] [∀ z, IsDomain (B z)]
    [∀ z, Algebra A[X] (B z)] [∀ z, IsLocalization (M z) (B z)]
    (D : ∀ z, Subring (B z)) {κ : Type} (σ : ∀ z, κ → B z ≃+* B z)
    (hD : ∀ z, ∀ b : B z, b ∈ D z ↔ ∀ i, σ z i b = b)
    (a : ∀ z, D z) (e : T → ℕ) (he : ∀ z, 0 < e z)
    (ha : ∀ z, (a z : B z) = (algebraMap A[X] (B z) X)^(e z))
    (P : ∀ z, {i // z ∈ C i} → Ideal (D z))
    (hinj : ∀ z, Function.Injective (P z))
    (hmin : ∀ z i, (P z i).IsPrime ∧ a z ∈ P z i ∧
      ∀ J : Ideal (D z), J.IsPrime → a z ∈ J → J ≤ P z i → P z i ≤ J)
    (p : ι → Prop) :
    IsClopen (⋃ i : {i // p i}, C i.val) := by
  refine markedLocalMinimal473 C hc hcov (fun z => ↥(D z)) a P hinj hmin ?_ p
  intro z
  exact (localizedCoordinateMinimal473 (M z) (hm z) (D z) (σ z)
    (hD z) (a z) (e z) (he z) (ha z)).2

end Q473.Kummer473
