import CommonNativeInside
namespace Q473Plus.Effect.FiniteProof.Extend19
variable {I : Type} [DecidableEq I] {A : I → Type}

def projectTag (i : I) : (ℕ ⊕ (Σ j, A j)) → Option (A i)
  | .inl _ => none
  | .inr ⟨j,b⟩ => if h : j = i then some (h ▸ b) else none

theorem tag_spec (i : I) (z : ℕ ⊕ (Σ j, A j)) (b : A i) :
    projectTag i z = some b ↔ z = .inr ⟨i,b⟩ := by
  rcases z with n | ⟨j,c⟩
  · simp [projectTag]
  by_cases h : j = i
  · subst j
    simp [projectTag]
  · simp [projectTag,h]

variable (check : ∀ i, A i → Instruction (A i) → ℕ → Bool)

def checkWithin (a : Σ i, A i) (u : Instruction (ℕ ⊕ (Σ i, A i))) (t : ℕ) : Bool :=
  match u with
  | .extend z => ((projectTag a.1 z).map fun b => check a.1 a.2 (.extend b) t).getD false
  | .split z w =>
    match projectTag a.1 z, projectTag a.1 w with
    | some b,some d => check a.1 a.2 (.split b d) t
    | _,_ => false
  | .leaf n => check a.1 a.2 (.leaf n) t
  | _ => false

theorem checkWithinSound (localOcc : ∀ i, A i → ℕ → Prop) (occ : ℕ ⊕ (Σ i, A i) → ℕ → Prop)
    (same : ∀ i b, occ (.inr ⟨i,b⟩) = localOcc i b)
    (sound : ∀ i a u t, check i a u t = true → ∀ k, localOcc i a k →
      sampleCheck (localOcc i) k u)
    (a : Σ i, A i) (u : Instruction (ℕ ⊕ (Σ i, A i))) (t : ℕ)
    (ok : checkWithin check a u t = true) (k : ℕ) (hk : localOcc a.1 a.2 k) :
    sampleCheck occ k u := by
  obtain ⟨i,a⟩ := a
  cases u with
  | extend z =>
    cases hz : projectTag i z with
    | none => simp [checkWithin,hz] at ok
    | some b =>
      rw [(tag_spec i z b).mp hz,sampleCheck,same]
      exact sound i a (.extend b) t (by simpa [checkWithin,hz] using ok) k hk
  | split z w =>
    cases hz : projectTag i z with
    | none => simp [checkWithin,hz] at ok
    | some b =>
      cases hw : projectTag i w with
      | none => simp [checkWithin,hz,hw] at ok
      | some d =>
        rw [(tag_spec i z b).mp hz,(tag_spec i w d).mp hw]
        have h := sound i a (.split b d) t (by simpa [checkWithin,hz,hw] using ok) k hk
        simpa only [sampleCheck,same] using h
  | leaf n => exact sound i a (.leaf n) t ok k hk
  | _ => simp [checkWithin] at ok
#print axioms checkWithinSound
end Q473Plus.Effect.FiniteProof.Extend19