import Q473Plus.CongruenceRigidity
import Q473Plus.BettiTypes

namespace Q473Plus
open Cad TopologicalSpace
variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

set_option maxHeartbeats 1600000 in
theorem cad_betti_numbered_embeddings {F Ω X : Type} [Field F] [Field Ω] [Algebra F Ω]
    [IsGalois F Ω] [IsAlgClosed Ω] [CharZero F] (E : X → IntermediateField F Ω)
    [∀ x, FiniteDimensional F (E x)]
    (u : ∀ x, AlgebraicClosure (E x) ≃ₐ[E x] Ω)
    (τ : ∀ x, (AlgebraicClosure (E x) ≃ₐ[E x] AlgebraicClosure (E x)) →* Ambient)
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {t : Set k}
    {K : IntermediateField (IntermediateField.adjoin ℚ t) k}

    (charts : ∀ j : Fin (d+1),
      ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I)
        (_ : TopologicalSpace C) (_ : TopologicalSpace.NoetherianSpace C)
        (cfg : {x // Module.finrank F (E x) = j.val} → C)
        , BettiCharts p I cfg
        (fun x => (configurationRep (E x.val)
          (Fintype.equivFinOfCardEq ((AlgHom.card F (E x.val) Ω).trans x.property))
          ((τ x.val).comp (residueTransport (E x.val) (u x.val)))).range) t K) :
    ∀ j : Fin (d+1), BettiRealization
      (fun x : {x // Module.finrank F (E x) = j.val} => (τ x.val).range) t K := by
  intro j
  obtain ⟨I,C,di,fi,tc,nc,cfg,h⟩ := charts j
  let Y := {x // Module.finrank F (E x) = j.val}
  let e : ∀ x : Y, (E x.val →ₐ[F] Ω) ≃ Fin j.val :=
    fun x => Fintype.equivFinOfCardEq ((AlgHom.card F (E x.val) Ω).trans x.property)
  let R := fun x : Y => (τ x.val).comp (residueTransport (E x.val) (u x.val))
  refine ⟨I,di,fi,C,Frames (Fin j.val) Ambient,Fin j.val,tc,nc,
    inferInstance,inferInstance,frameAction (Fin j.val) Ambient,F,Ω,inferInstance,
    inferInstance,inferInstance,cfg,frameStalk (Fin j.val) Ambient,fun x => E x.val,
    fun x => configurationRep (E x.val) (e x) (R x),R,e,?_,
    fun x => (frame_galois (E x.val) (e x) (R x)).choose_spec.1,
    fun x => (frame_galois (E x.val) (e x) (R x)).choose_spec.2,h⟩
  intro x
  ext a
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨residueTransport (E x.val) (u x.val) s, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨b, rfl⟩ := residueTransport_surjective (E x.val) (u x.val) s
    exact ⟨b, rfl⟩

theorem cad_empty_degree_zero {F Ω X : Type} [Field F] [Field Ω] [Algebra F Ω]
    (E : X → IntermediateField F Ω) [∀ x, FiniteDimensional F (E x)] :
    IsEmpty {x // Module.finrank F (E x) = 0} :=
  ⟨fun x => (Nat.ne_of_gt (show 0 < Module.finrank F (E x.val) from Module.finrank_pos)) x.property⟩

end Q473Plus


