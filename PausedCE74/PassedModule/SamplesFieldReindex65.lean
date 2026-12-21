import SearchChart

namespace Q473Plus.Effect.FiniteProof

theorem samplesFieldReindex65 {Ω Ω' : Type*} {p r m t : ℕ}
    (e : Ω ↪ Ω') (q : Fin t ↪ Fin m)
    (C : (Fin r ⊕ Fin p → Ω) → Prop) (D : (Fin r ⊕ Fin p → Ω') → Prop)
    (transfer : ∀ y, C y → D (fun j => e (y j)))
    (x : Fin p → Ω) (v : Fin m → Fin r → Ω) (hv : Function.Injective v)
    (hx : ∀ i, C (Sum.elim (v i) x)) :
    Function.Injective (fun i : Fin t => fun j => e (v (q i) j)) ∧
    ∀ i : Fin t, D (Sum.elim (fun j => e (v (q i) j)) (fun j => e (x j))) := by
  constructor
  · intro i k hik
    apply q.injective
    apply hv
    funext j
    exact e.injective (congrFun hik j)
  · intro i
    have hrow := transfer (Sum.elim (v (q i)) x) (hx (q i))
    have heq : (fun j => e (Sum.elim (v (q i)) x j)) =
        Sum.elim (fun j => e (v (q i) j)) (fun j => e (x j)) := by
      funext j
      cases j <;> rfl
    rw [heq] at hrow
    exact hrow

#print axioms samplesFieldReindex65
end Q473Plus.Effect.FiniteProof
