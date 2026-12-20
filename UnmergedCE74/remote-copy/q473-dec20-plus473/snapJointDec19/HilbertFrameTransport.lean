import HilbertFrameOrbit

namespace Q473Plus.Effect.Payload
open Matrix Atlas

variable {K L R V I : Type} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module L V] {r n : ℕ} {arity : I → Type}

/-- Labelled cones, including single points and the three factors of the graph. -/
def hilbertPush {U W : Type} (f : U → W)
    (S : ∀ i, Set (arity i → U)) : ∀ i, Set (arity i → W) :=
  fun i => (fun x => f ∘ x) '' S i

theorem hilbertPush_comp {U W T : Type} (g : W → T) (f : U → W)
    (S : ∀ i, Set (arity i → U)) :
    hilbertPush g (hilbertPush f S) = hilbertPush (g ∘ f) S := by
  funext i
  unfold hilbertPush
  rw [Set.image_image]
  rfl

/-- Compare the decoded cones with the simultaneous image of the source.
The coding relation is partial, so an invalid target cannot pass. -/
def hilbertConeTransport
    (code : (Fin n → L) → (∀ i, Set (arity i → Fin r → L)) → Prop)
    (A : Matrix (Fin r) (Fin r) L) (x z : Fin n → L) : Prop :=
  ∃ S, code x S ∧ code z (hilbertPush (fun v => A *ᵥ v) S)

theorem hilbertConeFrameOrbit (c : R → K) (orbit : Query R (Fin n ⊕ Fin n))
    (S : ∀ i, Set (arity i → V))
    (embed : (V ≃ₗ[L] (Fin r → L)) → Fin n → L)
    (code : (Fin n → L) → (∀ i, Set (arity i → Fin r → L)) → Prop)
    (decodeUnique : ∀ x s t, code x s → code x t → s = t)
    (encodeUnique : ∀ x y s, code x s → code y s → x = y)
    (rep : ∀ a, code (embed a) (hilbertPush (fun v => a v) S))
    (test : ∀ x z : Fin n → L, Query.holds c orbit (Sum.elim x z) ↔
      ∃ A B : Matrix (Fin r) (Fin r) L, A * B = 1 ∧ B * A = 1 ∧
        hilbertConeTransport code A x z) :
    (∀ a b, Query.holds c orbit (Sum.elim (embed a) (embed b))) ∧
    (∀ a z, Query.holds c orbit (Sum.elim (embed a) z) →
      ∃ b : (Fin r → L) ≃ₗ[L] (Fin r → L), embed (a.trans b) = z) := by
  apply hilbertFrameOrbit c orbit embed (hilbertConeTransport code) test
  intro a b A h z
  have he : hilbertPush (fun v => A *ᵥ v) (hilbertPush (fun v => a v) S) =
      hilbertPush (fun v => b v) S := by
    rw [hilbertPush_comp]
    have eq : (fun v => A *ᵥ v) ∘ (fun v => a v) = (fun v => b v) := funext h
    rw [eq]
  constructor
  · rintro ⟨T, hx, hz⟩
    rw [decodeUnique _ _ _ hx (rep a), he] at hz
    exact encodeUnique _ _ _ (rep b) hz
  · intro hz
    subst z
    exact ⟨_, rep a, he.symm ▸ rep b⟩

end Q473Plus.Effect.Payload
