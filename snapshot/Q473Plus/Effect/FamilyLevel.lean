import Q473Plus.Effect.PrimitiveGraphBasis
import Q473Plus.Effect.FamilyAddition
namespace Q473Plus.Effect.Atlas.Query
open Matrix
variable {R k Ω X : Type} [Field k] [Field Ω] [Algebra k Ω] [TopologicalSpace X]
  {r m n p : ℕ} {S : Set X}

def familyLevel (one : R) (d : ℕ) (power : ℕ → R)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (origin : Fin r → Fin p) (variety : Query R (Fin p ⊕ Fin 1 × Fin r))
    (graph : Query R (Fin p ⊕ Fin 3 × Fin r)) : Query R (Fin p) :=
  .both (realize (markedTorsion (.inl one)
    (specialize (rename (Sum.map id Prod.snd) variety)) (specialize graph)
    (level d) origin mark) id)
    (pairingQuery one (fun i j => power (symplecticEntry (level d) i j).val)
      e (liftTests one e mark variety graph))

theorem familyLevel_spec (c : R → k) (one : R) (hone : c one = 1) (ζ : k)
    (power : ℕ → R) (value : ∀ a, c (power a) = ζ ^ a)
    (e : Fin (m+m) × Fin r × Fin r ≃ Fin n) (mark : Fin (m+m) → Fin r → Fin p)
    (variety : Query R (Fin p ⊕ Fin 1 × Fin r)) (graph : Query R (Fin p ⊕ Fin 3 × Fin r))
    (x : Fin p → Ω) (d : ℕ) [NeZero (level d)] (hr : 0 < r)
    (primitive : IsPrimitiveRoot ζ (level d))
    (origin : Fin r → Fin p)
    (T : Set (Fin r → Ω)) [AddCommGroup T]
    (points : ∀ u, u ∈ T ↔ normalized u ∧ holds c variety (Sum.elim x (fun j => u j.2)))
    (law : ∀ a b t : T, holds c graph (Sum.elim x (triple a.val b.val t.val)) ↔ a + b = t)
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
    holds c (familyLevel one d power e mark origin variety graph) x ↔
      x ∘ origin = (0 : T).val ∧
      ∃ f : (Fin (m+m) → ZMod (level d)) ≃+ torsionPoints (level d) T,
        (∀ i, x ∘ mark i = (f (Pi.single i 1)).val.val) ∧
        ∀ i j, w (f (Pi.single i 1)) (f (Pi.single j 1)) = symplecticEntry (level d) i j := by
  let P := rename (Sum.map id (Prod.snd : Fin 1 × Fin r → Fin r)) variety
  have hp (u) : u ∈ T ↔ normalized u ∧ holds (familyCoeff c x) (specialize P) u := by
    unfold P
    rw [specialize_spec,points,holds_rename]
    have h : Sum.elim x u ∘ Sum.map id (Prod.snd : Fin 1 × Fin r → Fin r) =
        Sum.elim x (fun j => u j.2) := by funext j;cases j <;> rfl
    rw [h]
  have hg (a b t : T) : holds (familyCoeff c x) (specialize graph) (triple a.val b.val t.val) ↔
      a + b = t := (specialize_spec graph c x _).trans (law a b t)
  rw [familyLevel,holds,realize_spec,Function.comp_id,
    markedTorsion_spec _ _ _ _ _ _ _ T hp hg]
  let pair := pairingQuery one (fun i j : Fin (m+m) => power (symplecticEntry (level d) i j).val)
    e (liftTests one e mark variety graph)
  have he := basisQuery_spec (.inl one) (specialize P) (specialize graph) origin mark
    (familyCoeff c x) T hp hg x (recode (fun a => .coeff (Sum.inl a))
      Formula.var pair) w card
  have evalPair : holds (familyCoeff c x) (recode (fun a => .coeff (Sum.inl a))
      Formula.var pair) x ↔ holds c pair x := by
    rw [recode_spec c _ _ _ x (by intro a; simp [Formula.poly,familyCoeff])]
    simp [Formula.poly]
  have hpair (b : Fin (m+m) → torsionPoints (level d) T) (hb : ∀ i, x ∘ mark i = (b i).val.val) :
      holds c pair x ↔ ∀ i j, w (b i) (b j) = symplecticEntry (level d) i j := by
    obtain ⟨χ,inj,root,ev⟩ := primitive_character (Ω := Ω) ζ primitive
    obtain ⟨U,B,dual,comm,add⟩ := lifts b hb
    have hz (i j : Fin (m+m)) : c (power (symplecticEntry (level d) i j).val) ^ level d = 1 := by
      rw [value,pow_right_comm,primitive.pow_eq_one,one_pow]
    simp only [ev] at comm
    unfold pair
    rw [graph_pairing c one hone _ e mark variety graph x d hr hz
      (fun i j => χ (w (b i) (b j))) (fun _ _ => root _) U B dual comm v irr nz span closed cone add]
    simp only [value,ev,inj.eq_iff]
  specialize he (fun b hb => evalPair.trans (hpair b hb))
  rw [holds,markedTorsion_spec _ _ _ _ _ _ _ T hp hg,evalPair] at he
  exact he
end Q473Plus.Effect.Atlas.Query
