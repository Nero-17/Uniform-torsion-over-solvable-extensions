import CadEmbeddingFin
import CadStalk09

namespace Q473Plus
open Cad TopologicalSpace
variable {p g d : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

set_option maxHeartbeats 1800000 in
theorem cad_betti_degree_stalk {F Ω X : Type} [Field F] [Field Ω] [Algebra F Ω]
    [IsAlgClosed Ω] [CharZero F] (E : X → IntermediateField F Ω)
    [∀ x, FiniteDimensional F (E x)]
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (t : Set k)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    (G : Fin (d+1) → Type) [∀ j, Group (G j)] [∀ j, MulAction (G j) (Fin j.val)]
    (A : ∀ j, StalkAction (G j) Ambient (Fin j.val))
    (σ : ∀ j : Fin (d+1), {x // Module.finrank F (E x) = j.val} → (Ω ≃ₐ[F] Ω) →* G j)
    (he : ∀ (j : Fin (d+1)) (x : {x // Module.finrank F (E x) = j.val}) (s : Ω ≃ₐ[F] Ω),
      let e := Fintype.equivFinOfCardEq ((AlgHom.card F (E x.val) Ω).trans x.property)
      e (s.toAlgHom.comp (E x.val).val) = σ j x s • e (E x.val).val)
    (charts : ∀ j : Fin (d+1), 0 < j.val →
      Nonempty {x // Module.finrank F (E x) = j.val} →
      ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I)
        (_ : TopologicalSpace C) (_ : TopologicalSpace.NoetherianSpace C)
        (cfg : {x // Module.finrank F (E x) = j.val} → C),
        BettiCharts p I cfg (fun x => (σ j x).range) t K) :
    ∀ j : Fin (d+1), BettiRealization
      (fun x : {x // Module.finrank F (E x) = j.val} =>
        let e := Fintype.equivFinOfCardEq ((AlgHom.card F (E x.val) Ω).trans x.property)
        blockImage (MulAction.stabilizer (G j) (e (E x.val).val))
          ((A j).onBlock (e (E x.val).val)) (σ j x).range) t K := by
  classical
  intro j
  let Y := {x // Module.finrank F (E x) = j.val}
  let e : ∀ x : Y, (E x.val →ₐ[F] Ω) ≃ Fin j.val :=
    fun x => Fintype.equivFinOfCardEq ((AlgHom.card F (E x.val) Ω).trans x.property)
  by_cases h : Nonempty Y
  · have pos : 0 < j.val := by
      obtain ⟨x⟩ := h
      exact (show 0 < Module.finrank F (E x.val) from Module.finrank_pos).trans_eq x.property
    obtain ⟨I,C,di,fi,tc,nc,cfg,b⟩ := charts j pos h
    exact betti_of_stalk_action09 t K I cfg (A j) (fun x => E x.val) (σ j) e (he j) b
  · letI : IsEmpty Y := ⟨fun x => h ⟨x⟩⟩
    letI : TopologicalSpace Y := ⊥
    letI : _root_.Finite Y := _root_.Finite.of_injective (fun _ : Y => ()) (fun x => isEmptyElim x)
    refine betti_of_stalk_action09 t K (Fin 0) (id : Y → Y) (A j)
      (fun x => E x.val) (σ j) e (he j) ?_
    intro Z hz
    obtain ⟨x,_⟩ := hz.nonempty
    exact isEmptyElim x

end Q473Plus


