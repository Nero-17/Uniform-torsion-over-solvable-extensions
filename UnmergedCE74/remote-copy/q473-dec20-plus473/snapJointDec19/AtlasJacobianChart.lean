import AtlasJacobianParam

namespace Q473Plus.Effect.Atlas.Query
variable {K : Type} [Field K] [Algebra K ℂ] {b c : ℕ}

theorem encodeJacChart (E : List (Formula ℂ (Fin b)))
    (G : Fin b → Formula ℂ (Fin b))
    (B : Fin E.length → Fin E.length → Fin E.length → Formula ℂ (Fin b))
    (C : Fin b → Fin E.length → Formula ℂ (Fin b))
    (z : Fin c → ℂ) (e : Formula ℂ (Fin b) → Formula K (Fin b ⊕ Fin c))
    (he : ∀ u, specializeGraphParameter z (e (E.get u)) = E.get u)
    (hg : ∀ i, specializeGraphParameter z (e (G i)) = G i)
    (hb : ∀ i u v, specializeGraphParameter z (e (B i u v)) = B i u v)
    (hc : ∀ i u, specializeGraphParameter z (e (C i u)) = C i u)
    (hq : ∀ j, ((E.get j).substitute G).poly id =
       ∑ u, ∑ v, (B j u v).poly id * ((E.get u).poly id * (E.get v).poly id))
    (hx : ∀ i, (Formula.sub (G i) (.var i)).poly id =
       ∑ u, (C i u).poly id * (E.get u).poly id) :
    ∃ (B' : Fin (E.map e).length → Fin (E.map e).length → Fin (E.map e).length →
        Formula K (Fin b ⊕ Fin c))
      (C' : Fin b → Fin (E.map e).length → Formula K (Fin b ⊕ Fin c)),
      holds id (jacobianParam (E.map e) (e ∘ G) B' C') z := by
  let r : Fin (E.map e).length ≃ Fin E.length := finCongr (List.length_map (f := e) (as := E))
  have hr (u : Fin (E.map e).length) :
      specializeGraphParameter z ((E.map e).get u) = E.get (r u) := by
    simp only [List.get_eq_getElem, List.getElem_map]
    exact he (r u)
  refine ⟨fun i u v => e (B (r i) (r u) (r v)), fun i u => e (C i (r u)), ?_⟩
  have ez : algebraMap ℂ ℂ ∘ z = z := by funext i; simp
  rw [← ez, jacobianParam_spec]
  simp only [hr, Function.comp_apply, hg, hb, hc, hq, hx]
  constructor
  · intro j
    symm
    apply Fintype.sum_equiv r
    intro u
    apply Fintype.sum_equiv r
    intro v
    rfl
  · intro i
    symm
    apply Fintype.sum_equiv r
    intro u
    rfl

#print axioms encodeJacChart
end Q473Plus.Effect.Atlas.Query

