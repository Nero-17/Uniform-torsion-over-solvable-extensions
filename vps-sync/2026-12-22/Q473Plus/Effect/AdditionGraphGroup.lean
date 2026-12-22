import Q473Plus.Effect.GroupStructure
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}

theorem addition_graph_group (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
    (c : R → k) (solver : Query R Empty → Bool)
    (correct : ∀ q, solver q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (test : solver (bijectiveSentence one (pairTarget one P) (graphOutput one G)) = true)
    (S : Set (Fin r → Ω)) (points : ∀ v, v ∈ S ↔ normalized v ∧ holds c P v)
    (inside : ∀ a b : S, ∀ u : Fin r → Ω, normalized u →
      holds c G (triple a.val b.val u) → holds c P u) :
    solver (groupSentence one P G) = true ↔
      ∃ A : AddCommGroup S, ∀ a b d : S, holds c G (triple a.val b.val d.val) ↔ a + b = d := by
  have law (a b : S) : ∃! u : Fin r → Ω, normalized u ∧ holds c G (triple a.val b.val u) := by
    let v := Fin.append a.val b.val
    have h₁ : v ∘ Fin.castAdd r = a.val := by funext i; simp [v]
    have h₂ : v ∘ Fin.natAdd r = b.val := by funext i; exact Fin.append_right a.val b.val i
    have valid : holds c (pairTarget one P) v := by
      rw [pairTarget_spec,h₁,h₂]
      exact ⟨(points _).mp a.property,(points _).mp b.property⟩
    have h := (bijectiveSentence_spec c one _ _).mp ((correct _).mp test) v valid
    simpa only [graphOutput_spec,h₁,h₂] using h
  choose u hu using fun a b => (law a b).exists
  let op : S → S → S := fun a b => ⟨u a b,(points _).mpr
    ⟨(hu a b).1,inside a b _ (hu a b).1 (hu a b).2⟩⟩
  have graph (a b d : S) : holds c G (triple a.val b.val d.val) ↔ op a b = d := by
    constructor
    · intro h
      exact Subtype.ext ((law a b).unique (hu a b) ⟨((points _).mp d.property).1,h⟩)
    · rintro rfl
      exact (hu a b).2
  rw [correct,groupSentence_group one P G c S points op graph]
  constructor
  · rintro ⟨A,h⟩
    exact ⟨A,fun a b d => (graph a b d).trans (by rw [h])⟩
  · rintro ⟨A,h⟩
    exact ⟨A,fun a b => (h a b _).mp ((graph a b _).mpr rfl)⟩
end Q473Plus.Effect.Atlas.Query
