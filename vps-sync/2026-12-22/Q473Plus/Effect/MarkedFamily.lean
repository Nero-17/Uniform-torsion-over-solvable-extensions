import Q473Plus.Effect.FamilyLevel
namespace Q473Plus.Effect.Atlas.Query
open Matrix
variable {R k Ω X : Type} [Field k] [Field Ω] [Algebra k Ω] [TopologicalSpace X]
  {r m n p : ℕ} {S : Set X}

def markedFamily (one : R) (d : ℕ) (power : ℕ → R)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (origin : Fin r → Fin p) (variety : Query R (Fin p ⊕ Fin 1 × Fin r))
    (graph : Query R (Fin p ⊕ Fin 3 × Fin r)) : Query R (Fin p) :=
  .both (familyAddition one (rename (Sum.map id Prod.snd) variety) graph)
    (familyLevel one d power e mark origin variety graph)

theorem markedFamily_spec (c : R → k) (one : R) (hone : c one = 1) (ζ : k)
    (power : ℕ → R) (value : ∀ a, c (power a) = ζ ^ a)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r)) (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (x : Fin p → Ω) (d : ℕ) [NeZero (level d)] (hr : 0 < r)
    (primitive : IsPrimitiveRoot ζ (level d))
    (origin : Fin r → Fin p)
    (T : Set (Fin r → Ω)) [AddCommGroup T]
    (points : ∀ u, u ∈ T ↔ normalized u ∧ holds c variety (Sum.elim x (fun j => u j.2)))
    (law : ∀ a b : T, ∀ u : Fin r → Ω, normalized u →
      (holds c graph (Sum.elim x (triple a.val b.val u)) ↔ (a + b).val = u))
    (w : torsionPoints (level d) T →+ torsionPoints (level d) T →+ ZMod (level d))
    (card : Nat.card (torsionPoints (level d) T) = level d ^ (m+m))
    (v : X → Fin r → Ω) (irr : IsIrreducible S) (nz : ∀ y ∈ S, v y ≠ 0)
    (span : Submodule.span Ω (v '' S) = ⊤)
    (closed : ∀ f : (Fin r → Ω) →ₗ[Ω] Ω, IsClosed {y | f (v y) = 0})
    (cone : ∀ y : Fin r → Ω, y ≠ 0 ∧ holds c variety (Sum.elim x (fun j => y j.2)) ↔ y ∈ v '' S)
    (lifts : ∀ b : Fin (m+m) → torsionPoints (level d) T, (∀ i, x ∘ mark i = (b i).val.val) →
      ∃ (U : Fin (m+m) → Matrix (Fin r) (Fin r) Ω) (B : Fin (m+m) → (Matrix (Fin r) (Fin r) Ω)ˣ),
        (∀ i, (B i).val * (U i)ᵀ = 1) ∧
        (∀ i j, U i * U j = algebraMap k Ω (ζ ^ (w (b i) (b j)).val) ^ 2 • (U j * U i)) ∧
        ∀ i y, y ∈ S → ∀ u : Fin r → Ω, u ≠ 0 →
          (holds c graph (Sum.elim x (triple (v y) (x ∘ mark i) u)) ↔
            ∃ a : Ω, u = a • ((B i).val *ᵥ v y))) :
    holds c (markedFamily one d power e mark origin variety graph) x ↔
      x ∘ origin = (0 : T).val ∧
      ∃ f : (Fin (m+m) → ZMod (level d)) ≃+ torsionPoints (level d) T,
        (∀ i, x ∘ mark i = (f (Pi.single i 1)).val.val) ∧
        ∀ i j, w (f (Pi.single i 1)) (f (Pi.single j 1)) = symplecticEntry (level d) i j := by
  have hg (a b t : T) : holds c graph (Sum.elim x (triple a.val b.val t.val)) ↔ a + b = t :=
    (law a b t.val ((points _).mp t.property).1).trans Subtype.val_inj
  have hp (u) : u ∈ T ↔ normalized u ∧ holds c
      (rename (Sum.map id (Prod.snd : Fin 1 × Fin r → Fin r)) variety) (Sum.elim x u) := by
    rw [points,holds_rename]
    have eq : Sum.elim x u ∘ Sum.map id (Prod.snd : Fin 1 × Fin r → Fin r) =
        Sum.elim x (fun j => u j.2) := by funext j;cases j <;> rfl
    rw [eq]
  rw [markedFamily,holds,familyAddition_spec _ _ _ c x T hp,
    familyLevel_spec c one hone ζ power value e mark variety graph x d hr primitive origin T
      points hg w card v irr nz span closed cone lifts]
  exact and_iff_right ⟨inferInstance,law⟩
end Q473Plus.Effect.Atlas.Query
