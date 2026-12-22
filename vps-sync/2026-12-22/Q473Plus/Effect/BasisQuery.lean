import Q473Plus.Effect.MarkedTorsionQuery
import Q473Plus.Effect.SymplecticEntry
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω I : Type} [Field k] [Field Ω] [Algebra k Ω] {r m N : ℕ} [NeZero N]

theorem basisQuery_spec (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
    (origin : Fin r → I) (mark : Fin (m+m) → Fin r → I)
    (c : R → k) (S : Set (Fin r → Ω)) [AddCommGroup S]
    (points : ∀ v, v ∈ S ↔ normalized v ∧ holds c P v)
    (graph : ∀ a b d : S, holds c G (triple a.val b.val d.val) ↔ a + b = d)
    (x : I → Ω) (pairTest : Query R I)
    (w : torsionPoints N S →+ torsionPoints N S →+ ZMod N)
    (card : Nat.card (torsionPoints N S) = N ^ (m+m))
    (pair : ∀ b : Fin (m+m) → torsionPoints N S, (∀ i, x ∘ mark i = (b i).val.val) →
      (holds c pairTest x ↔ ∀ i j, w (b i) (b j) = symplecticEntry N i j)) :
    holds c (.both (markedTorsion one P G N origin mark) pairTest) x ↔
      x ∘ origin = (0 : S).val ∧
      ∃ e : (Fin (m+m) → ZMod N) ≃+ torsionPoints N S,
        (∀ i, x ∘ mark i = (e (Pi.single i 1)).val.val) ∧
        ∀ i j, w (e (Pi.single i 1)) (e (Pi.single j 1)) = symplecticEntry N i j := by
  rw [holds,markedTorsion_spec one P G N origin mark c S points graph]
  constructor
  · rintro ⟨⟨ho,b,hb⟩,hp⟩
    let t : Fin (m+m) → torsionPoints N S := fun i => ⟨b i,(hb i).2⟩
    have ht := (pair t (fun i => (hb i).1)).mp hp
    obtain ⟨e,he⟩ := symplectic_basis t w ht card
    refine ⟨ho,e,fun i => ?_,fun i j => ?_⟩
    · rw [he];exact (hb i).1
    · rw [he,he];exact ht i j
  · rintro ⟨ho,e,hm,he⟩
    exact ⟨⟨ho,fun i => (e (Pi.single i 1)).val,fun i => ⟨hm i,(e (Pi.single i 1)).property⟩⟩,
      (pair (fun i => e (Pi.single i 1)) hm).mpr he⟩
end Q473Plus.Effect.Atlas.Query
