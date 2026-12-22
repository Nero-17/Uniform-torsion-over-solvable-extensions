import Q473Plus.Effect.FiniteRelationQuery
namespace Q473Plus.Effect.Atlas.Query
open MvPolynomial Module
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {n m d l : ℕ}

def uniformRelations (one : R) (base : Query R (Fin l))
    (g : Fin m → Formula (R ⊕ Fin l) (Fin n))
    (s : Fin d → Formula (R ⊕ Fin l) (Fin n)) : Query R Empty :=
  .all l (rename Sum.inl (.imp base (realize (finiteRelations (.inl one) g s) Empty.elim)))

theorem uniformRelations_spec (c : R → k) (one : R) (base : Query R (Fin l))
    (g : Fin m → Formula (R ⊕ Fin l) (Fin n))
    (s : Fin d → Formula (R ⊕ Fin l) (Fin n)) :
    holds c (uniformRelations one base g s) (Empty.elim : Empty → Ω) ↔
      ∀ x : Fin l → Ω, holds c base x →
        holds (familyCoeff c x) (finiteRelations (.inl one) g s) (Empty.elim : Empty → Ω) := by
  rw [uniformRelations,holds]
  apply forall_congr'
  intro x
  rw [holds_rename,holds,realize_spec]
  change (holds c base x → holds (familyCoeff c x) _ (x ∘ Empty.elim)) ↔ _
  rw [show x ∘ (Empty.elim : Empty → Fin l) = Empty.elim from funext fun i => i.elim]

theorem uniformRelations_card [Infinite Ω] (ref : HermannBound Ω)
    (c : R → k) (one : R) (hc : c one = 1)
    (solve : Query R Empty → Bool)
    (correct : ∀ q, solve q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (base : Query R (Fin l)) (g : Fin m → Formula (R ⊕ Fin l) (Fin n))
    (s : Fin d → Formula (R ⊕ Fin l) (Fin n))
    (ok : solve (uniformRelations one base g s) = true)
    (x : Fin l → Ω) (hx : holds c base x)
    {X : Type*} (coords : X ↪ (Fin n → Ω))
    (zero : ∀ y j, aeval (coords y) ((g j).poly (familyCoeff c x)) = 0) :
    Finite X ∧ Nat.card X ≤ d := by
  have t := (uniformRelations_spec c one base g s).mp ((correct _).mp ok) x hx
  let I := Ideal.span (Set.range fun j => (g j).poly (familyCoeff c x))
  obtain ⟨S,hs,hd⟩ := finiteRelations_span ref (familyCoeff c x) (.inl one)
    (by simp [familyCoeff,hc]) g s t
  let A := MvPolynomial (Fin n) Ω ⧸ I
  let : Module.Finite Ω A := Module.Finite.of_fg_top ⟨S,hs⟩
  have vanish (y : X) : I ≤ RingHom.ker (aeval (R := Ω) (coords y)).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact zero y j
  let ev : X → (A →ₐ[Ω] Ω) := fun y =>
    Ideal.Quotient.liftₐ I (aeval (coords y)) (fun _ h => vanish y h)
  have inj : Function.Injective ev := by
    intro y z h
    apply coords.injective
    funext i
    have e := DFunLike.congr_fun h (Ideal.Quotient.mk I (MvPolynomial.X i))
    change aeval (R := Ω) (coords y) (MvPolynomial.X i) = aeval (R := Ω) (coords z) (MvPolynomial.X i) at e
    simpa using e
  have hdim := finrank_span_le_ncard (R := Ω) (S : Set A) S.finite_toSet
  rw [hs,finrank_top,Set.ncard_coe_finset] at hdim
  exact ⟨Finite.of_injective ev inj,(Nat.card_le_card_of_injective ev inj).trans
    ((card_algHom_le_finrank Ω A Ω).trans (hdim.trans hd))⟩
end Q473Plus.Effect.Atlas.Query

