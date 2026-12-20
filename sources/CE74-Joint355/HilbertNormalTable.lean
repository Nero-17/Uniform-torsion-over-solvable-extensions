import HilbertNormalRead

namespace Q473Plus.Effect.Payload.HilbertBoundedCode
variable {L I : Type} [Field L] {arity : I → Type} {n r : ℕ}

/-- A fixed finite collection of evaluation tables, shared by all cones.
A row records its pivot flag or an entry of the expansion in the selected
independent columns. The selector depends only on the evaluated cone. -/
structure Table (L I : Type) [Field L] (arity : I → Type) (n r : ℕ) where
  component : Fin n → I
  width : Fin n → ℕ
  eval : ∀ j, Fin (width j) → (arity (component j) → Fin r → L) → L
  source : ∀ j, Fin (width j)
  entry : ∀ j, Option (Fin (width j))
  basis : ∀ j, Set (arity (component j) → Fin r → L) → Finset (Fin (width j))
  independent : ∀ j S, LinearIndependent L
    (fun k : ↥(basis j S) => fun x : S => eval j k.val x.val)

namespace Table

variable (T : Table L I arity n r)
def reads (S : ∀ i, Set (arity i → Fin r → L)) (x : Fin n → L) : Prop :=
  ∀ j, let C := S (T.component j)
       let B := T.basis j C
       match T.entry j with
       | none => x j = if T.source j ∈ B then 1 else 0
       | some k => ∃ a : ↥B → L,
           (∀ v ∈ C, T.eval j (T.source j) v = ∑ l : ↥B, a l * T.eval j l.val v) ∧
           x j = if hk : k ∈ B then a ⟨k,hk⟩ else 0

theorem functional {S : ∀ i, Set (arity i → Fin r → L)} {x z : Fin n → L}
    (hx : T.reads S x) (hz : T.reads S z) : x = z := by
  funext j
  have h := hx j
  have g := hz j
  dsimp only at h g
  cases e : T.entry j with
  | none =>
    rw [e] at h g
    exact h.trans g.symm
  | some k =>
    rw [e] at h g
    obtain ⟨a, ha, ax⟩ := h
    obtain ⟨b, hb, bz⟩ := g
    have he := coefficient_unique (S (T.component j))
      (fun l : ↥(T.basis j (S (T.component j))) => T.eval j l.val)
      (T.eval j (T.source j)) (T.independent j _) a b ha hb
    subst b
    exact ax.trans bz.symm

theorem injective (R : (Fin n → L) → ∀ i, Set (arity i → Fin r → L))
    (valid : (Fin n → L) → Prop) (h : ∀ x, valid x → T.reads (R x) x) :
    Set.InjOn R {x | valid x} := by
  intro x hx y hy e
  exact T.functional (e ▸ h x hx : T.reads (R y) x) (h y hy)

#print axioms injective
end Table
end Q473Plus.Effect.Payload.HilbertBoundedCode
