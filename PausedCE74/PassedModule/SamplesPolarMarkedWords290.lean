import SamplesPolarReadTree270
import SamplesPolarRawLabels273
import SamplesPolarRawWords271

namespace Q473Plus.Effect.Payload
open Atlas CategoryTheory AlgebraicGeometry GeometricFamily GeometricFamily.Ranked
open GeometricFamily.Ranked.ChildTags Q473Plus.Effect.Machine Q473Plus.Effect.FiniteProof

theorem polarMarkedWords290 {K M T : Type} [Field K] [Field M]
    {d : Ranked K} {N a w t r : ℕ} (s : Stage d N) (h : s.Valid)
    (i : Option (Fin N))  :
    ∀ b, (s.actualLabels h (some i)).family.valid b →
    ∀
    (p : (s.actualLabels h (some i)).family.points b ↪ T)
    (z : Fin r → M) (y : (s.actualLabels h (some i)).family.points b → Fin a → M)
    (f : (Fin a → M) → Option T) (hf : ∀ x, f (y x) = some (p x))
    (P : Fin w → (Fin r → M) → (Fin a → M) → Prop)
    (den : (Fin r → M) → (Fin a → M) → Fin t → M)
    (mem : ∀ x, ∃ j, P j z (y x)) (nz : ∀ x j, den z (y x) j ≠ 0),
    ∃ read : (Fin a → M) → Option ((s.actualLabels h (some i)).family.points b),
      (∀ x, read (y x) = some x) ∧
      ∀ l : ℕ,
        Function.Injective (fun v : Fin l → (s.actualLabels h (some i)).family.points b =>
          fun k => y (v k)) ∧
        ∀ v : Fin l → (s.actualLabels h (some i)).family.points b,
          (fun k => read (y (v k))) = (fun k => some (v k)) ∧
          (∀ k, ∃ j, P j z (y (v k))) ∧ ∀ k j, den z (y (v k)) j ≠ 0 := by
  intro b hb p z y f hf P den mem nz
  obtain ⟨read, recover, hmem, hnz⟩ :=
    polarRawLabels273 p y f hf (fun u => ∃ j, P j z u) (den z) mem nz
  exact ⟨read, recover, polarRawWords271 z y read recover P den hmem hnz⟩

#print axioms polarMarkedWords290
end Q473Plus.Effect.Payload
