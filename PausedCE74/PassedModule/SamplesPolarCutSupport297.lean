import SamplesPolarCutPoint295

namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry Payload Payload.GeometricFamily

theorem polarCutSupport297 {K J : Type} [Field K] [Finite J]
    (E : Set (MvPolynomial J K)) (d : ℕ)
    (b : Spec (CommRingCat.of K) ⟶ (cutFamily E d).B)
    (hb : (cutFamily E d).valid b) :
    ∃ (a : Fin d → K) (e : (cutFamily E d).points b ↪ coefficientFibre E d a),
      ∀ (l : ℕ) (v : Fin l → (cutFamily E d).points b),
        Nonempty (Set.range v ≃ Set.range (fun i => (e (v i)).val)) ∧
        Nat.card (Set.range v) = Nat.card (Set.range (fun i => (e (v i)).val)) := by
  obtain ⟨a, ⟨e⟩⟩ := polarCutPoint295 E d b hb
  refine ⟨a, e, ?_⟩
  intro l v
  let f : Set.range v → Set.range (fun i => (e (v i)).val) :=
    fun x => ⟨(e x.val).val, by
      obtain ⟨i, hi⟩ := x.property
      exact ⟨i, congrArg (fun t => (e t).val) hi⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hv : (f x).val = (f y).val := congrArg (fun z : Set.range (fun i => (e (v i)).val) => z.val) h
      change (e x.val).val = (e y.val).val at hv
      exact Subtype.ext (e.injective (Subtype.ext hv))
    · rintro ⟨_, i, rfl⟩
      exact ⟨⟨v i, i, rfl⟩, rfl⟩
  let u := Equiv.ofBijective f hf
  exact ⟨⟨u⟩, Nat.card_congr u⟩

#print axioms polarCutSupport297
end Q473Plus.Effect.Degree
