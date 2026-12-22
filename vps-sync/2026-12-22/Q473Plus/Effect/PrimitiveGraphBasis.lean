import Q473Plus.Effect.PrimitiveCharacter
namespace Q473Plus.Effect.Atlas.Query
open Matrix
variable {R k Ω X : Type} [Field k] [Field Ω] [Algebra k Ω] [TopologicalSpace X]
  {r m n p : ℕ} {S : Set X}

theorem primitive_graph_basis (c : R → k) (one : R) (hone : c one = 1) (ζ : k)
    (power : ℕ → R) (value : ∀ a, c (power a) = ζ ^ a)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r)) (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (x : Fin p → Ω) (d : ℕ) [NeZero (level d)] (hr : 0 < r)
    (primitive : IsPrimitiveRoot ζ (level d))
    (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r)) (origin : Fin r → Fin p)
    (T : Set (Fin r → Ω)) [AddCommGroup T]
    (points : ∀ u, u ∈ T ↔ normalized u ∧ holds c P u)
    (law : ∀ a b t : T, holds c G (triple a.val b.val t.val) ↔ a + b = t)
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
    holds c (.both (markedTorsion one P G (level d) origin mark)
      (pairingQuery one (fun i j => power (symplecticEntry (level d) i j).val) e (liftTests one e mark variety graph))) x ↔
      x ∘ origin = (0 : T).val ∧
      ∃ f : (Fin (m+m) → ZMod (level d)) ≃+ torsionPoints (level d) T,
        (∀ i, x ∘ mark i = (f (Pi.single i 1)).val.val) ∧
        ∀ i j, w (f (Pi.single i 1)) (f (Pi.single j 1)) = symplecticEntry (level d) i j := by
  obtain ⟨χ,inj,root,ev⟩ := primitive_character (Ω := Ω) ζ primitive
  refine graph_basis c one hone _ e mark variety graph x d hr χ inj root ?_
    P G origin T points law w card v irr nz span closed cone ?_
  · intro i j
    rw [value,ev]
  · intro b hb
    obtain ⟨U,B,dual,comm,add⟩ := lifts b hb
    refine ⟨U,B,dual,?_,add⟩
    intro i j
    rw [← ev,comm]
end Q473Plus.Effect.Atlas.Query
