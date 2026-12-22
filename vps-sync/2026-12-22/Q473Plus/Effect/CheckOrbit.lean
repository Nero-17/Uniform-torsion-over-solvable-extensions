import Q473Plus.Effect.OrbitSentence
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {p : ℕ}

def checkOrbit (decideSentence : Query R Empty → Bool) (one : R)
    (valid : Query R (Fin p)) (orbit : Query R (Fin p ⊕ Fin p)) (D : PresentationCode R p) :=
  decideSentence (orbitSentence one valid orbit D)

theorem checkOrbit_spec (c : R → k) (decideSentence : Query R Empty → Bool)
    (correct : ∀ q, decideSentence q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (one : R) (valid : Query R (Fin p)) (orbit : Query R (Fin p ⊕ Fin p))
    (v : (Fin p → Ω) → Prop) (o : (Fin p → Ω) → (Fin p → Ω) → Prop)
    (hv : ∀ x, holds c valid x ↔ v x)
    (ho : ∀ x y, holds c orbit (Sum.elim x y) ↔ o x y) (D : PresentationCode R p) :
    checkOrbit decideSentence one valid orbit D = true ↔ acceptable c v o D := by
  rw [checkOrbit,correct,orbitSentence_spec]
  have ev : (fun x : Fin p → Ω => holds c valid x) = v := funext fun x => propext (hv x)
  have eo : (fun x y : Fin p → Ω => holds c orbit (Sum.elim x y)) = o :=
    funext fun x => funext fun y => propext (ho x y)
  rw [ev,eo]
end Q473Plus.Effect.Atlas.Query
