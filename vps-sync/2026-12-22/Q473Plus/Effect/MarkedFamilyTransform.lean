import Q473Plus.Effect.MarkedTransform
namespace Q473Plus.Effect.Atlas.Query
open Matrix
variable {R k Ω X : Type} [Field k] [Field Ω] [Algebra k Ω] [TopologicalSpace X]
  {r m n p : ℕ} {S : Set X}

theorem markedFamily_transform (c : R → k) (one : R) (hone : c one = 1) (ζ : k)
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
            ∃ a : Ω, u = a • ((B i).val *ᵥ v y)))
    (x₂ : Fin p → Ω) {S₂ : Set X}
    (T₂ : Set (Fin r → Ω)) [AddCommGroup T₂]
    (points₂ : ∀ u, u ∈ T₂ ↔ normalized u ∧ holds c variety (Sum.elim x₂ (fun j => u j.2)))
    (law₂ : ∀ a b : T₂, ∀ u : Fin r → Ω, normalized u →
      (holds c graph (Sum.elim x₂ (triple a.val b.val u)) ↔ (a + b).val = u))
    (w₂ : torsionPoints (level d) T₂ →+ torsionPoints (level d) T₂ →+ ZMod (level d))
    (v₂ : X → Fin r → Ω) (irr₂ : IsIrreducible S₂) (nz₂ : ∀ y ∈ S₂, v₂ y ≠ 0)
    (span₂ : Submodule.span Ω (v₂ '' S₂) = ⊤)
    (closed₂ : ∀ f : (Fin r → Ω) →ₗ[Ω] Ω, IsClosed {y | f (v₂ y) = 0})
    (cone₂ : ∀ y : Fin r → Ω, y ≠ 0 ∧ holds c variety (Sum.elim x₂ (fun j => y j.2)) ↔ y ∈ v₂ '' S₂)
    (lifts₂ : ∀ b : Fin (m+m) → torsionPoints (level d) T₂, (∀ i, x₂ ∘ mark i = (b i).val.val) →
      ∃ (U : Fin (m+m) → Matrix (Fin r) (Fin r) Ω) (B : Fin (m+m) → (Matrix (Fin r) (Fin r) Ω)ˣ),
        (∀ i, (B i).val * (U i)ᵀ = 1) ∧
        (∀ i j, U i * U j = algebraMap k Ω (ζ ^ (w₂ (b i) (b j)).val) ^ 2 • (U j * U i)) ∧
        ∀ i y, y ∈ S₂ → ∀ u : Fin r → Ω, u ≠ 0 →
          (holds c graph (Sum.elim x₂ (triple (v₂ y) (x₂ ∘ mark i) u)) ↔
            ∃ a : Ω, u = a • ((B i).val *ᵥ v₂ y)))
    (g : T ≃+ T₂)
    (pair : ∀ a b, w₂ (markedTorsionEquiv (level d) g a)
      (markedTorsionEquiv (level d) g b) = w a b)
    (zeroSlot : ∀ t : T, x ∘ origin = t.val → x₂ ∘ origin = (g t).val)
    (slots : ∀ i (t : T), x ∘ mark i = t.val → x₂ ∘ mark i = (g t).val)
    (hx : holds c (markedFamily one d power e mark origin variety graph) x) :
    holds c (markedFamily one d power e mark origin variety graph) x₂ := by
  have card₂ : Nat.card (torsionPoints (level d) T₂) = level d ^ (m+m) :=
    (Nat.card_congr (markedTorsionEquiv (level d) g).toEquiv).symm.trans card
  have h := (markedFamily_spec c one hone ζ power value e mark variety graph x d hr
    primitive origin T points law w card v irr nz span closed cone lifts).mp hx
  apply (markedFamily_spec c one hone ζ power value e mark variety graph x₂ d hr
    primitive origin T₂ points₂ law₂ w₂ card₂ v₂ irr₂ nz₂ span₂ closed₂ cone₂ lifts₂).mpr
  exact marked_transform T T₂ g x x₂ origin mark w w₂ pair zeroSlot slots h
end Q473Plus.Effect.Atlas.Query

