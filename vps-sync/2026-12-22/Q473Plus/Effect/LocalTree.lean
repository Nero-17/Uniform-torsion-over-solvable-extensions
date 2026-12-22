import Q473Plus.Effect.LocalBound

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open Machine
variable {K : Type} [Field K]

inductive Tree : Ranked K → ℕ → Prop where
  | node (a : Ranked K)
      (p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩))
      (h : handles ⟨a,trivial⟩ a.family p)
      (v : Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩ → Option ℕ)
      (y : ℕ) (run : evalPartial v p = some y)
      (children : ∀ c ∈ support p, ∀ m, v c = some m → Tree c.val.val m) :
      Tree a y

theorem Tree.sound {a : Ranked K} {y : ℕ} (tree : Tree a y) :
    Degree.familyBound a.family y := by
  induction tree with
  | node a p h v y run _ ih => exact h.local_bound v run ih

theorem Tree.join (a : Ranked K)
    (p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩))
    (h : handles ⟨a,trivial⟩ a.family p)
    (children : ∀ c ∈ support p, ∃ m, Tree c.val.val m) :
    ∃ m, Tree a m := by
  classical
  let w := fun c => if hc : c ∈ support p then (children c hc).choose else 0
  let v := fun c => if c ∈ support p then some (w c) else none
  have run : evalPartial v p = some (p.evaluate w) :=
    (support_congr v (fun c => some (w c)) p (fun c hc => by simp [v,hc])).trans
      (evalPartial_total w p)
  refine ⟨_,Tree.node a p h v _ run ?_⟩
  intro c hc m eq
  have em : (children c hc).choose = m := by simpa [v,w,hc] using eq
  rw [← em]
  exact (children c hc).choose_spec

#print axioms Tree.join
#print axioms Tree.sound
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
