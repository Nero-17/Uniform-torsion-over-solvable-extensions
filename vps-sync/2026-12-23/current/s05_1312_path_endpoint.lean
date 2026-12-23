import s05_1312_cover
import s05_1312_loop

namespace Q473.PathEndpoint1312

open Q473.Cover1312 Q473.LatticeLoop1312

variable {V : Type*} [NormedAddCommGroup V] (Λ : AddSubgroup V) [DiscreteTopology Λ]

noncomputable def fromZero (γ : Path (0 : V ⧸ Λ) 0) : C(unitInterval, V) :=
  (quotient_cover Λ).1.liftPath γ (0 : V) γ.source

theorem fromZero_zero (γ : Path (0 : V ⧸ Λ) 0) : fromZero Λ γ 0 = 0 :=
  (quotient_cover Λ).1.liftPath_zero γ (0 : V) γ.source

theorem projects (γ : Path (0 : V ⧸ Λ) 0) (t : unitInterval) :
    QuotientAddGroup.mk (fromZero Λ γ t) = γ t :=
  congrFun ((quotient_cover Λ).1.liftPath_lifts γ (0 : V) γ.source) t

noncomputable def endpoint (γ : Path (0 : V ⧸ Λ) 0) : Λ :=
  ⟨fromZero Λ γ 1, (QuotientAddGroup.eq_zero_iff _).mp
    ((projects Λ γ 1).trans γ.target)⟩

variable [NormedSpace ℝ V]

theorem endpoint_loop (x : Λ) : endpoint Λ (loop Λ x) = x := by
  have h : (segment (x : V) : unitInterval → V) = ⇑(fromZero Λ (loop Λ x)) := by
    unfold fromZero
    apply ((quotient_cover Λ).1.eq_liftPath_iff _).mpr
    exact ⟨(segment (x : V)).continuous, funext (lift_and_difference Λ x).1,
      (segment (x : V)).source⟩
  apply Subtype.ext
  change fromZero Λ (loop Λ x) 1 = (x : V)
  exact (congrFun h 1).symm.trans (segment (x : V)).target

theorem endpoint_surjective : Function.Surjective (endpoint Λ) :=
  fun x => ⟨loop Λ x, endpoint_loop Λ x⟩

end Q473.PathEndpoint1312
