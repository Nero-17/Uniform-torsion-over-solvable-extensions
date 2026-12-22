import Q473Plus.Effect.MarkedFamily
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r m n p : ℕ}

theorem markedFamily_group (one : R) (d : ℕ) (power : ℕ → R)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (origin : Fin r → Fin p) (variety : Query R (Fin p ⊕ Fin 1 × Fin r))
    (graph : Query R (Fin p ⊕ Fin 3 × Fin r)) (c : R → k) (x : Fin p → Ω)
    (T : Set (Fin r → Ω))
    (points : ∀ u, u ∈ T ↔ normalized u ∧ holds c variety (Sum.elim x (fun j => u j.2)))
    (ok : holds c (markedFamily one d power e mark origin variety graph) x) :
    ∃ A : AddCommGroup T,
      (∀ a b : T, ∀ u : Fin r → Ω, normalized u →
        (holds c graph (Sum.elim x (triple a.val b.val u)) ↔ (a + b).val = u)) ∧
      x ∘ origin = (0 : T).val ∧
      ∃ b : Fin (m+m) → torsionPoints (level d) T, ∀ i, x ∘ mark i = (b i).val.val := by
  let P := rename (Sum.map id (Prod.snd : Fin 1 × Fin r → Fin r)) variety
  have hp (u) : u ∈ T ↔ normalized u ∧ holds c P (Sum.elim x u) := by
    unfold P
    rw [points,holds_rename]
    have eq : Sum.elim x u ∘ Sum.map id (Prod.snd : Fin 1 × Fin r → Fin r) =
        Sum.elim x (fun j => u j.2) := by funext j;cases j <;> rfl
    rw [eq]
  rw [markedFamily,holds,familyAddition_spec one P graph c x T hp,familyLevel,holds,
    realize_spec,Function.comp_id] at ok
  obtain ⟨⟨A,law⟩,tors,_⟩ := ok
  have hq (u) : u ∈ T ↔ normalized u ∧ holds (familyCoeff c x) (specialize P) u :=
    (hp u).trans (and_congr Iff.rfl (specialize_spec P c x u).symm)
  have hg (a b t : T) : holds (familyCoeff c x) (specialize graph) (triple a.val b.val t.val) ↔
      a + b = t := (specialize_spec graph c x _).trans
        ((law a b t.val ((points _).mp t.property).1).trans Subtype.val_inj)
  obtain ⟨ho,b,hb⟩ := (markedTorsion_spec _ _ _ _ _ _ _ T hq hg _).mp tors
  exact ⟨A,law,ho,fun i => ⟨b i,(hb i).2⟩,fun i => (hb i).1⟩
end Q473Plus.Effect.Atlas.Query
