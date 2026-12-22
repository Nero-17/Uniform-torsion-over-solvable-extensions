import Q473Plus.Effect.AdditionGraphGroup
namespace Q473Plus.Effect.Atlas.Query
variable {R k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] {r : ℕ}

def outputInside (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r)) : Query R Empty :=
  .all (r+r) (.imp (rename Sum.inl (pairTarget one P))
    (.all r (.imp (rename (Sum.map id Sum.inl) (graphOutput one G)) (rename Sum.inl P))))

theorem outputInside_spec (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
    (c : R → k) (S : Set (Fin r → Ω)) (points : ∀ v, v ∈ S ↔ normalized v ∧ holds c P v) :
    holds c (outputInside one P G) (Empty.elim : Empty → Ω) ↔
      ∀ a b : S, ∀ u : Fin r → Ω, normalized u →
        holds c G (triple a.val b.val u) → holds c P u := by
  simp only [outputInside,holds,holds_rename]
  have ev (x : Fin (r+r) → Ω) (u : Fin r → Ω) :
      Sum.elim u (Sum.elim x (Empty.elim : Empty → Ω)) ∘ Sum.map id Sum.inl = Sum.elim u x := by
    funext j; cases j <;> rfl
  simp only [ev,graphOutput_spec]
  constructor
  · intro h a b u hu hg
    let x := Fin.append a.val b.val
    have h₁ : x ∘ Fin.castAdd r = a.val := by funext i; exact Fin.append_left _ _ i
    have h₂ : x ∘ Fin.natAdd r = b.val := by funext i; exact Fin.append_right _ _ i
    have hp : holds c (pairTarget one P) x := by
      rw [pairTarget_spec,h₁,h₂]
      exact ⟨(points _).mp a.property,(points _).mp b.property⟩
    exact h x hp u ⟨hu,by rw [h₁,h₂];exact hg⟩
  · intro h x hx u hu
    obtain ⟨ha,hb⟩ := (pairTarget_spec c one P x).mp hx
    exact h ⟨_,(points _).mpr ha⟩ ⟨_,(points _).mpr hb⟩ u hu.1 hu.2

def additionTest (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r)) : Query R Empty :=
  .both (bijectiveSentence one (pairTarget one P) (graphOutput one G))
    (.both (outputInside one P G) (groupSentence one P G))

theorem additionTest_group (one : R) (P : Query R (Fin r)) (G : Query R (Fin 3 × Fin r))
    (c : R → k) (solver : Query R Empty → Bool)
    (correct : ∀ q, solver q = true ↔ holds c q (Empty.elim : Empty → Ω))
    (S : Set (Fin r → Ω)) (points : ∀ v, v ∈ S ↔ normalized v ∧ holds c P v)
    (ok : solver (additionTest one P G) = true) :
    ∃ A : AddCommGroup S, ∀ a b d : S, holds c G (triple a.val b.val d.val) ↔ a + b = d := by
  rw [correct,additionTest,holds,holds] at ok
  exact (addition_graph_group one P G c solver correct ((correct _).mpr ok.1) S points
    ((outputInside_spec one P G c S points).mp ok.2.1)).mp ((correct _).mpr ok.2.2)
end Q473Plus.Effect.Atlas.Query
