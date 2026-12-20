import SearchCover
import SearchPower
import SearchFamily

namespace Q473Plus.Effect.FiniteProof
open Machine

inductive Instruction (α : Type) where
  | leaf (d : ℕ)
  | split (l r : α)
  | restrict (pieces : List α)
  | branches (d : ℕ) (child : α)
  | extend (child : α)
  | project (base : α) (fibres : List α)

deriving instance Encodable for Instruction

variable {α : Type}

def plans : Instruction α → List (Strata α)
  | .leaf d => [.finite d]
  | .split l r => [.add (.recurse l) (.recurse r)]
  | .restrict ps => ps.map Strata.recurse
  | .branches d b => [.cover d (.recurse b)]
  | .extend b => [.recurse b]
  | .project b fs => [.power fs.length b (fun i => fs[i]?.getD b)]

open scoped Classical in
def sampleCheck (occ : α → ℕ → Prop) (k : ℕ) : Instruction α → Prop
  | .leaf d => k ≤ d
  | .split l r => ∃ i j, (i = 0 ∨ occ l i) ∧ (j = 0 ∨ occ r j) ∧ k ≤ i + j
  | .restrict ps => ∃ c ∈ ps, occ c k
  | .branches d b => ∃ (s : Finset ℕ) (f : ℕ → ℕ), k = s.card ∧
      (s.image f).card ≤ d ∧ ∀ y ∈ s.image f, occ b (s.filter (fun x => f x = y)).card
  | .extend b => occ b k
  | .project b fs => ∃ (s : Finset ℕ) (op : List ℕ → Prop), k = s.card ∧
      (¬ op [] → occ b s.card) ∧
      (∀ xs : List ℕ, xs.length < fs.length → (∀ x ∈ xs, x ∈ s) →
        op xs → occ (fs[xs.length]?.getD b) (s.filter (fun x => ¬ op (x :: xs))).card) ∧
      (∀ xs : List ℕ, xs.length = fs.length → (∀ x ∈ xs, x ∈ s) → ¬ op xs)

theorem sample_rep (occ : α → ℕ → Prop) (k : ℕ) (u : Instruction α)
    (h : sampleCheck occ k u) :
    ∃ p ∈ plans u, Represents (fun c m => m = 0 ∨ occ c m) p k := by
  cases u with
  | leaf d => exact ⟨.finite d,by simp [plans],.finite h⟩
  | split l r =>
    obtain ⟨i,j,hi,hj,le⟩ := h
    exact ⟨.add (.recurse l) (.recurse r),by simp [plans],.add (.recurse hi) (.recurse hj) le⟩
  | restrict ps =>
    obtain ⟨c,hc,hk⟩ := h
    exact ⟨.recurse c,List.mem_map.mpr ⟨c,hc,rfl⟩,.recurse (Or.inr hk)⟩
  | branches d b =>
    obtain ⟨s,f,rfl,hd,hp⟩ := h
    exact ⟨_,List.mem_cons_self,cover_image occ b d s f hd hp⟩
  | extend b => exact ⟨.recurse b,by simp [plans],.recurse (Or.inr h)⟩
  | project b fs =>
    obtain ⟨s,op,rfl,base,fibres,top⟩ := h
    exact ⟨_,List.mem_cons_self,samplePower occ b fs s op base fibres top⟩

variable [Encodable α] (verify : α → Instruction α → ℕ → Bool)

def parseCode (i : ℕ) : Option (α × List (Strata α)) := do
  let (x,u,t) ← Encodable.decode (α := α × Instruction α × ℕ) i
  if verify x u t then some (x,plans u) else none

theorem parse_local (occ : α → ℕ → Prop)
    (hv : ∀ x u t, verify x u t = true → ∀ k, occ x k → sampleCheck occ k u)
    (j : ℕ) (a : α) (ps : List (Strata α)) (ok : parseCode verify j = some (a,ps))
    (k : ℕ) (hk : occ a k) :
    ∃ p ∈ ps, Represents (fun c m => m = 0 ∨ occ c m) p k := by
  unfold parseCode at ok
  obtain ⟨⟨x,u,t⟩,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  change (if verify x u t then some (x,plans u) else none) = some (a,ps) at ok
  split at ok
  · rename_i yes
    cases Option.some.inj ok
    exact sample_rep occ k u (hv _ u t yes k hk)
  · contradiction

theorem emit_code [DecidableEq α] (x : α) (u : Instruction α) (t : ℕ)
    (yes : verify x u t = true)
    (children : ∀ y ∈ (plans u).flatMap support, ∃ m, Derives (readPlans (parseCode verify)) (y,m)) :
    ∃ n, Derives (readPlans (parseCode verify)) (x,n) := by
  refine joinPlans _ (Encodable.encode (x,u,t)) x (plans u) ?_ children
  unfold parseCode
  rw [Encodable.encodek]
  simp [yes]

#print axioms emit_code
#print axioms parse_local
end Q473Plus.Effect.FiniteProof
