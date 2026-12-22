import Q473Plus.Effect.CommonDenominator
import Q473Plus.Effect.PrimitiveDenom
namespace Q473Plus.Effect.RelativeConstants
variable {A S : Type} [CommRing A] [CommRing S] [Algebra A S]
noncomputable def commonChart (B : Subalgebra A S) (a : A)
    (h : ∀ x : S, a • x ∈ B) :
    Localization.Away (algebraMap A B a) ≃ₐ[A] Localization.Away (algebraMap A S a) := by
  let f := B.val
  let r := algebraMap A B a
  let U := Localization.Away r
  let V := Localization.Away (f r)
  let g : U →ₐ[A] V := ⟨IsLocalization.Away.map U V f.toRingHom r, by
    intro t
    change IsLocalization.Away.map U V f.toRingHom r (algebraMap B U (algebraMap A B t)) = _
    unfold IsLocalization.Away.map
    rw [IsLocalization.map_eq]
    rfl⟩
  refine AlgEquiv.ofBijective g ⟨?_, ?_⟩
  · apply (IsLocalization.Away.map_injective_iff (S := U) V f.toRingHom r).mpr
    intro x hx
    exact ⟨0, by rw [pow_zero, one_mul]; exact Subtype.ext hx⟩
  · apply (IsLocalization.Away.map_surjective_iff U V f.toRingHom r).mpr
    intro x
    refine ⟨⟨a • x, h x⟩, 1, ?_⟩
    rw [pow_one]
    exact Algebra.smul_def a x
#print axioms commonChart
open IntermediateField
variable {K L : Type} [Field K] [Field L] [IsDomain A] [IsDomain S] [Module.Finite A S]
  [Algebra A K] [IsFractionRing A K] [Algebra S L] [IsFractionRing S L] [Algebra K L]
theorem primitive_chart
    (comm : (algebraMap S L).comp (algebraMap A S) = (algebraMap K L).comp (algebraMap A K))
    (z : L) (hz : K⟮z⟯ = ⊤) :
    ∃ (s : S) (a : A), a ≠ 0 ∧ K⟮algebraMap S L s⟯ = ⊤ ∧
      Nonempty (Localization.Away (algebraMap A (Algebra.adjoin A {s}) a) ≃ₐ[A]
        Localization.Away (algebraMap A S a)) := by
  obtain ⟨s,hs⟩ := scale_primitive comm z hz
  obtain ⟨a,ha,h⟩ := Q473Plus.Dominance.finite_common_denominator (Algebra.adjoin A {s})
    (fun x => by simpa only [Algebra.smul_def] using primitive_denom comm s hs x)
  exact ⟨s,a,ha,hs,⟨commonChart _ a h⟩⟩
#print axioms primitive_chart
end Q473Plus.Effect.RelativeConstants
