import SearchFinite
import Q473Plus.Effect.LocalBound

namespace Q473Plus.Effect.FiniteProof
open Machine
variable {α : Type} [DecidableEq α] [Encodable α]

def value (a : α) : List (α × ℕ) → ℕ
  | [] => 0
  | (b,n) :: t => if a = b then n else value a t

def maximum (w : α → ℕ) : List (Strata α) → ℕ
  | [] => 0
  | p :: t => max (p.evaluate w) (maximum w t)

theorem le_maximum (w : α → ℕ) (ps : List (Strata α)) (p : Strata α)
    (hp : p ∈ ps) : p.evaluate w ≤ maximum w ps := by
  induction ps with
  | nil => simp at hp
  | cons q t ih =>
    rw [maximum]
    rcases List.mem_cons.mp hp with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

def instantiate (a : α) (ps : List (Strata α)) (t : List (α × ℕ)) : Rule α :=
  ⟨(ps.flatMap support).map (fun c => (c,value c t)),(a,maximum (fun c => value c t) ps)⟩

variable (parse : ℕ → Option (α × List (Strata α)))

def readPlans (i : ℕ) : Option (Rule α) := do
  let (j,t) ← Encodable.decode (α := ℕ × List (α × ℕ)) i
  let (a,ps) ← parse j
  return instantiate a ps t

theorem joinPlans (j : ℕ) (a : α) (ps : List (Strata α))
    (ok : parse j = some (a,ps))
    (children : ∀ c ∈ ps.flatMap support, ∃ m, Derives (readPlans parse) (c,m)) :
    ∃ n, Derives (readPlans parse) (a,n) := by
  have gather (l : List α) (hl : l ⊆ ps.flatMap support) :
      ∃ t : List (α × ℕ), ∀ c ∈ l, Derives (readPlans parse) (c,value c t) := by
    induction l with
    | nil => exact ⟨[],by simp⟩
    | cons b l ih =>
      obtain ⟨n,hn⟩ := children b (hl (by simp))
      obtain ⟨t,ht⟩ := ih (fun _ h => hl (List.mem_cons_of_mem _ h))
      refine ⟨(b,n) :: t,?_⟩
      intro c hc
      by_cases h : c = b
      · subst c
        simpa [value] using hn
      · rw [value,if_neg h]
        exact ht c ((List.mem_cons.mp hc).resolve_left h)
  obtain ⟨t,ht⟩ := gather (ps.flatMap support) (fun _ h => h)
  refine ⟨_,Derives.node (Encodable.encode (j,t)) (instantiate a ps t) ?_ ?_⟩
  · unfold readPlans
    rw [Encodable.encodek]
    simp [ok]
  · intro q hq
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    exact ht c hc

theorem checkedPlans (occurs : α → ℕ → Prop)
    (localCheck : ∀ j a ps, parse j = some (a,ps) → ∀ k, occurs a k →
      ∃ p ∈ ps, Represents (fun c m => m = 0 ∨ occurs c m) p k)
    (a : α) (h : ∃ n, Derives (readPlans parse) (a,n)) (k : ℕ) (hk : occurs a k) :
    k ≤ (bound (readPlans parse) a h).val := by
  refine correct (readPlans parse) occurs ?_ a h k hk
  intro i r hr
  unfold readPlans at hr
  obtain ⟨⟨j,t⟩,_,hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨⟨b,ps⟩,ok,hr⟩ := Option.bind_eq_some_iff.mp hr
  change some (instantiate b ps t) = some r at hr
  cases Option.some.inj hr
  intro ih n hn
  obtain ⟨p,hp,rep⟩ := localCheck j b ps ok n hn
  apply le_trans _ (le_maximum (fun c => value c t) ps p hp)
  apply rep.le_on_support
  intro c hc m hm
  rcases hm with rfl | hm
  · exact Nat.zero_le _
  · exact ih (c,value c t) (List.mem_map.mpr
      ⟨c,List.mem_flatMap.mpr ⟨p,hp,hc⟩,rfl⟩) m hm

#print axioms joinPlans
#print axioms checkedPlans
end Q473Plus.Effect.FiniteProof
