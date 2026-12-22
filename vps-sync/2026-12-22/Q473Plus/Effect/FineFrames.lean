import Q473Plus.Effect.FrameCode
import Q473Plus.Effect.OrbitCoordinateModel
import Q473Plus.Effect.QueryConjugate
namespace Q473Plus.Effect.Atlas
open Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p n : ℕ}

theorem holds_over_base (σ : Ω ≃ₐ[k] Ω) (c : R → k) {I : Type}
    (a : Query R I) (x : I → Ω) :
    holds c a (σ ∘ x) ↔ holds c a x := by
  have e := holds_common_field c (algebraMap k Ω ∘ c) (Ω := Ω) (fun r => by simp) a
  rw [e, e x]
  exact conjugate σ _ (fun r => σ.commutes (c r)) a x

structure FineFrames (c : R → k) (valid : Query R (Fin p))
    (orbit : Query R (Fin p ⊕ Fin p)) (frames : Query R (Fin p ⊕ Fin n)) where
  T : Type
  point : T → Fin n → Ω
  inj : Function.Injective point
  classify : (Fin p → Ω) → T → Prop
  exist : ∀ t, holds c valid t ↔ ∃ z, classify t z
  equiv : ∀ s t, holds c orbit (Sum.elim s t) ↔ ∃ z, classify s z ∧ classify t z
  unique : ∀ t z w, classify t z → classify t w → z = w
  localize : ∀ z, ∃ s, holds c frames (Sum.elim s (point z))
  sound : ∀ s x, holds c frames (Sum.elim s x) → ∃ z, classify s z ∧ point z = x

namespace FineFrames
variable {c : R → k} {valid : Query R (Fin p)} {orbit : Query R (Fin p ⊕ Fin p)}
  {frames : Query R (Fin p ⊕ Fin n)}
  (F : FineFrames (Ω := Ω) c valid orbit frames)
include F
theorem relation (t : Fin p → Ω) (x : Fin n → Ω) :
    holds c (frameGraph frames orbit) (Sum.elim t x) ↔ ∃ z, F.classify t z ∧ F.point z = x := by
  rw [frameGraph_spec]
  constructor
  · rintro ⟨s,hs,ho⟩
    obtain ⟨z,hz,rfl⟩ := F.sound s x hs
    obtain ⟨w,hw,ht⟩ := (F.equiv _ _).mp ho
    exact ⟨w,ht,congrArg F.point (F.unique _ _ _ hw hz)⟩
  · rintro ⟨z,ht,rfl⟩
    obtain ⟨s,hs⟩ := F.localize z
    obtain ⟨w,hw,eq⟩ := F.sound _ _ hs
    obtain rfl := F.inj eq
    exact ⟨s,hs,(F.equiv _ _).mpr ⟨_,hw,ht⟩⟩

theorem fixed (t : Fin p → Ω) (z : F.T) (ht : F.classify t z) (σ : Ω ≃ₐ[k] Ω) :
    holds c orbit (Sum.elim (σ ∘ t) t) ↔ ∀ i, σ (F.point z i) = F.point z i := by
  have h := (holds_over_base σ c _ _).mpr ((F.relation t (F.point z)).mpr ⟨z,ht,rfl⟩)
  rw [aut_elim] at h
  obtain ⟨w,hw,eq⟩ := (F.relation _ _).mp h
  rw [F.equiv]
  constructor
  · rintro ⟨u,hu,hv⟩ i
    have he := (F.unique _ _ _ hw hu).trans (F.unique _ _ _ hv ht)
    exact congrFun (eq.symm.trans (congrArg F.point he)) i
  · intro hh
    have he := F.inj (eq.trans (funext hh))
    exact ⟨z,he ▸ hw,ht⟩

theorem terminates (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (qe : ∀ (I : Type) [Fintype I] (q : Query R I), ∃ a : Test R I,
      ∀ x : I → Ω, a.holds c x ↔ holds c q x) :
    ∃ D, checkOrbit solve one valid orbit D = true :=
  frame_code c one solve correct qe valid orbit frames F.point F.inj F.classify
    F.exist F.equiv F.unique F.localize F.sound
end FineFrames
end Q473Plus.Effect.Atlas
