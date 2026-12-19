import Q473Plus.Effect.CompareFamily
import Q473Plus.Effect.PointRadical
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r p t : ℕ}

theorem compareFamily_ideal [IsAlgClosed Ω] (c : R → k) (one : R)
    (q : Query R (Fin p ⊕ Fin t × Fin r)) (M : (Matrix (Fin r) (Fin r) Ω)ˣ)
    (x y : Fin p → Ω) (I J : Ideal (MvPolynomial (Fin t × Fin r) Ω))
    (hi : I.IsRadical) (hj : J.IsRadical)
    (image : ∀ z, holds c q (Sum.elim x z) ↔ actTuple M.val z ∈ zeroLocus Ω I)
    (target : ∀ z, holds c q (Sum.elim y z) ↔ z ∈ zeroLocus Ω J) :
    holds c (compareFamily one q) (Sum.elim (fun ij => M.val ij.1 ij.2) (Sum.elim x y)) ↔
      I = J := by
  rw [compareFamily_spec]
  constructor
  · intro h
    apply ideal_eq_of_points (Ω := Ω) hi hj
    ext z
    obtain ⟨v,rfl⟩ := (actTuple_bijective M).surjective z
    exact (image v).symm.trans ((h v).trans (target _))
  · rintro rfl z
    exact (image z).trans (target _).symm
end Q473Plus.Effect.Atlas.Query
