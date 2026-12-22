import Q473Plus.Effect.EmptyProjection
import Q473Plus.Effect.VerifiedCount

namespace Q473Plus.Effect.Machine

theorem finite_join {n : ℕ} (H : Fin n → List ℕ → Prop)
    (stable : ∀ i p q, H i p → H i (p ++ q))
    (each : ∀ i p, ∃ q, H i (p ++ q)) (p : List ℕ) :
    ∃ q, ∀ i, H i (p ++ q) := by
  suffices aux : ∀ s : Finset (Fin n), ∃ q, ∀ i ∈ s, H i (p ++ q) by
    obtain ⟨q, hq⟩ := aux Finset.univ
    exact ⟨q, fun i => hq i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert i s _ ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨r, hr⟩ := each i (p ++ q)
    refine ⟨q ++ r, ?_⟩
    intro j hj
    rw [← List.append_assoc]
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hr
    · exact stable j _ r (hq j hj)

end Q473Plus.Effect.Machine
namespace Q473Plus.Effect.Machine
variable {α : Type*} (dim : α → ℕ × ℕ)
  (read : α → ℕ → Candidate α) (verify : α → ℕ → Bool)
  (found : ∀ a, ∃ i, Candidate.accepts dim read verify a i = true)
  (H : α → List ℕ → Prop)

include found
theorem assemble
    (stable : ∀ a p q, H a p → H a (p ++ q))
    (append : ∀ a i, Candidate.accepts dim read verify a i = true →
      (∀ j < i, Candidate.accepts dim read verify a j = false) →
      ∀ p, (match read a i with
        | .terminal _ => True
        | .projection _ b f => H b p ∧ ∀ j, H (f j) p) →
        ∃ r : ℕ, H a (p ++ [r]))
    (a : α) (p : List ℕ) : ∃ q, H a (p ++ q) := by
  have ih (b : α) (lt : Prod.Lex (· < ·) (· < ·) (dim b) (dim a)) (s : List ℕ) :=
    assemble stable append b s
  let i := Nat.find (found a)
  have ok : Candidate.accepts dim read verify a i = true := Nat.find_spec (found a)
  have first : ∀ j < i, Candidate.accepts dim read verify a j = false := by
    intro j hj
    exact Bool.eq_false_iff.mpr (Nat.find_min (found a) hj)
  have down := (Bool.and_eq_true_iff.mp ok).2
  have step := append a i ok first
  cases e : read a i with
  | terminal d =>
    obtain ⟨r,hr⟩ := step p (by rw [e]; trivial)
    exact ⟨[r],hr⟩
  | projection n b f =>
    rw [e] at down
    obtain ⟨hb,hf⟩ := Bool.and_eq_true_iff.mp down
    obtain ⟨q,hq⟩ := ih b (Candidate.drop_ok dim hb) p
    obtain ⟨s,hs⟩ := finite_join (fun j => H (f j)) (fun j => stable (f j))
      (fun j => ih (f j) (Candidate.drop_ok dim (of_decide_eq_true hf j))) (p ++ q)
    obtain ⟨r,hr⟩ := step ((p ++ q) ++ s) (by rw [e]; exact ⟨stable b _ _ hq,hs⟩)
    exact ⟨q ++ s ++ [r],by simpa only [List.append_assoc] using hr⟩
termination_by dim a
decreasing_by exact lt
end Q473Plus.Effect.Machine


namespace Q473Plus.Effect.Machine

theorem countFamilies_unfold {α : Type*} (dim : α → ℕ × ℕ)
    (split : ∀ a, Strata (Smaller dim a)) (a : α) :
    countFamilies dim split a = (split a).evaluate (fun b => countFamilies dim split b.val) := by
  unfold countFamilies
  rw [familyBound]

theorem projectionBound_congr (b : ℕ) (f g : ℕ → ℕ) (n : ℕ)
    (h : ∀ i < n, f i = g i) : projectionBound b f n = projectionBound b g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [projectionBound, projectionBound, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h n (Nat.lt_succ_self n)]

end Q473Plus.Effect.Machine

namespace Q473Plus.Effect.Machine
open Candidate
theorem searched_eq_compile_first {α : Type*} (dim : α → ℕ × ℕ)
    (read : α → ℕ → Candidate α) (verify : α → ℕ → Bool)
    (found : ∀ a, ∃ i, accepts dim read verify a i = true) (a : α) (i : ℕ)
    (ok : accepts dim read verify a i = true)
    (first : ∀ j < i, accepts dim read verify a j = false) :
    searched dim read verify found a =
      compile dim a (read a i) (Bool.and_eq_true_iff.mp ok).2 := by
  let hit := scan (accepts dim read verify a) (found a) 0 (Nat.zero_le _)
  have e : hit.val = i := by
    apply le_antisymm
    · exact hit.property.2.le.trans (Nat.find_min' (found a) ok)
    · exact le_of_not_gt fun h => Bool.false_ne_true ((first _ h).symm.trans hit.property.1)
  subst i
  rfl
end Q473Plus.Effect.Machine

namespace Q473Plus.Effect.Machine
open Candidate
variable {α : Type*}
def candidateValue (v : α → ℕ) : Candidate α → ℕ
  | .terminal d => d
  | .projection n b f => projectionBound (v b) (fun i => if h : i < n then v (f ⟨i,h⟩) else 0) n

theorem compile_evaluate (dim : α → ℕ × ℕ) (a : α) (s : Candidate α)
    (ok : decreases dim a s = true) (v : α → ℕ) :
    (compile dim a s ok).evaluate (fun b => v b.val) = candidateValue v s := by
  cases s with
  | terminal => rfl
  | projection n b f =>
    simp only [compile, Strata.evaluate, candidateValue]
    apply projectionBound_congr
    intro i hi
    split <;> simp_all

theorem countFamilies_first (dim : α → ℕ × ℕ)
    (read : α → ℕ → Candidate α) (verify : α → ℕ → Bool)
    (found : ∀ a, ∃ i, accepts dim read verify a i = true) (a : α) (i : ℕ)
    (ok : accepts dim read verify a i = true)
    (first : ∀ j < i, accepts dim read verify a j = false) :
    countFamilies dim (searched dim read verify found) a =
      candidateValue (countFamilies dim (searched dim read verify found)) (read a i) := by
  rw [countFamilies_unfold, searched_eq_compile_first dim read verify found a i ok first]
  exact compile_evaluate dim a (read a i) _ _
end Q473Plus.Effect.Machine


namespace Q473Plus.Effect.Machine

private theorem projectionPrefix (b : ℕ) (f g : ℕ → ℕ) (n : ℕ)
    (e : ∀ i < n, f i = g i) : projectionBound b f n = projectionBound b g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [projectionBound, projectionBound, ih (fun i hi => e i (by omega)), e n (by omega)]

theorem projectionBound_foldl (b : ℕ) (xs : List ℕ) :
    projectionBound b (fun i => xs[i]?.getD 0) xs.length = xs.foldl max b := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, projectionBound, List.foldl_append]
    have h : projectionBound b (fun i => (xs ++ [x])[i]?.getD 0) xs.length =
        projectionBound b (fun i => xs[i]?.getD 0) xs.length := by
      apply projectionPrefix
      intro i hi
      rw [List.getElem?_append_left hi]
    rw [h, ih, List.getElem?_append_right (le_refl xs.length)]
    simp

theorem projectionBound_computable :
    Computable₂ (fun (b : ℕ) (xs : List ℕ) =>
      projectionBound b (fun i => xs[i]?.getD 0) xs.length) := by
  simp only [projectionBound_foldl]
  have step : Primrec₂ (fun (_ : ℕ × List ℕ) (p : ℕ × ℕ) => max p.1 p.2) :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldl Primrec.snd Primrec.fst step).to_comp

end Q473Plus.Effect.Machine


namespace Q473Plus.Effect.Machine

def arith (op : ℕ) (args : List ℕ) : ℕ :=
  if op = 0 then args.headD 0
  else if op = 1 then args[0]?.getD 0 + args[1]?.getD 0
  else if op = 2 then args[0]?.getD 0 * args[1]?.getD 0
  else projectionBound (args.headD 0) (fun i => args.tail[i]?.getD 0) args.tail.length

theorem arith_computable : Computable₂ arith := by
  have hd (xs : List ℕ) : xs.headD 0 = xs[0]?.getD 0 := by cases xs <;> rfl
  have get (i : ℕ) : Primrec (fun p : ℕ × List ℕ => p.2[i]?.getD 0) :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd (Primrec.const i))
      (Primrec.const 0)
  have step : Primrec₂ (fun (_ : ℕ × List ℕ) (p : ℕ × ℕ) => max p.1 p.2) :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  have test (i : ℕ) : PrimrecPred (fun p : ℕ × List ℕ => p.1 = i) :=
    Primrec.eq.comp Primrec.fst (Primrec.const i)
  change Computable (fun p : ℕ × List ℕ => arith p.1 p.2)
  simp only [arith, projectionBound_foldl, hd]
  exact (Primrec.ite (test 0) (get 0)
    (Primrec.ite (test 1) (Primrec.nat_add.comp (get 0) (get 1))
      (Primrec.ite (test 2) (Primrec.nat_mul.comp (get 0) (get 1))
        (Primrec.list_foldl (Primrec.list_tail.comp Primrec.snd) (get 0) step)))).to_comp

end Q473Plus.Effect.Machine

namespace Q473Plus.Effect.Machine
variable {α : Type*}
def candidateRequest (enc : α → ℕ) : Candidate α → ℕ × ℕ × List ℕ
  | .terminal d => (0,d,[])
  | .projection _ b f => (3,0,enc b :: List.ofFn (fun j => enc (f j)))

theorem candidate_arith (enc v : α → ℕ) (c : Candidate α) :
    let t := candidateRequest enc c
    arith t.1 (if t.1 = 0 then [t.2.1] else (candidateRequest v c).2.2) = candidateValue v c := by
  cases c with
  | terminal => rfl
  | projection n b f =>
    simp only [candidateRequest, candidateValue, arith, show (3 : ℕ) ≠ 0 by decide,
      show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, if_false,
      List.headD_cons, List.tail_cons, List.length_ofFn]
    apply projectionBound_congr
    intro i hi
    rw [List.getElem?_eq_getElem (by simpa using hi)]
    simp [hi]
end Q473Plus.Effect.Machine

namespace Q473Plus.Effect.Machine
open Computable
def runRows (step : List (ℕ × ℕ) → ℕ → Option (ℕ × ℕ)) (rows : List ℕ) :=
  rows.foldl (fun acc i => match step acc i with | none => acc | some r => r :: acc) []

theorem runRows_computable {step : List (ℕ × ℕ) → ℕ → Option (ℕ × ℕ)}
    (hs : Computable₂ step) : Computable (runRows step) := by
  let update := fun acc i => match step acc i with | none => acc | some r => r :: acc
  have hu : Computable₂ update := by
    refine (Computable.option_casesOn (hs.comp fst snd) fst
      (g := fun p r => r :: p.1) (list_cons.comp snd (fst.comp fst)).to₂).to₂.of_eq ?_
    rintro ⟨a,i⟩
    change Option.casesOn (step a i) a (fun r => r :: a) = update a i
    unfold update
    cases step a i <;> rfl
  let advance := fun (l : List ℕ) (p : ℕ × List (ℕ × ℕ)) => update p.2 (l[p.1]?.getD 0)
  have ha : Computable₂ advance :=
    (hu.comp (snd.comp snd) (option_getD (list_getElem?.comp fst (fst.comp snd)) (const 0))).to₂
  refine (Computable.nat_rec list_length (const []) ha).of_eq ?_
  intro l
  suffices ∀ n : ℕ, n ≤ l.length →
      Nat.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun i a => advance l (i,a)) n =
        (l.take n).foldl update [] by
    simpa [runRows,update] using this l.length le_rfl
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    change advance l (n, Nat.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun i a => advance l (i,a)) n) = _
    rw [ih (Nat.le_of_succ_le hn), List.take_succ_eq_append_getElem hn,
      List.foldl_append]
    simp [advance, List.getElem?_eq_getElem (show n < l.length from hn)]

theorem runRows_lookup_computable {step : List (ℕ × ℕ) → ℕ → Option (ℕ × ℕ)}
    (hs : Computable₂ step) : Computable₂ (fun (x t : ℕ) =>
      (runRows step ((Encodable.decode (α := List ℕ) t).getD [])).lookup x) :=
  (Primrec.listLookup.to_comp.comp fst
    ((runRows_computable hs).comp (option_getD (Computable.decode.comp snd) (const [])))).to₂
end Q473Plus.Effect.Machine

namespace Q473Plus.Effect.Machine
theorem row_hit (step : List (ℕ × ℕ) → ℕ → Option (ℕ × ℕ)) (p : List ℕ) (r k v : ℕ)
    (h : step (runRows step p) r = some (k,v)) :
    (runRows step (p ++ [r])).lookup k = some v := by
  unfold runRows at *
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, h]
  simp [List.lookup]

theorem rows_decode_surjective : ∀ p : List ℕ, ∃ t : ℕ,
    (Encodable.decode (α := List ℕ) t).getD [] = p := by
  intro p
  exact ⟨Encodable.encode p, by simp⟩
end Q473Plus.Effect.Machine

namespace Q473Plus.Effect.Machine

variable (step : List (ℕ × ℕ) → ℕ → Option (ℕ × ℕ)) (Good : ℕ → ℕ → Prop)
  (safe : ∀ acc i x y, (∀ k v, List.lookup k acc = some v → Good k v) →
    step acc i = some (x,y) → Good x y)

include safe in
theorem rows_sound (p : List ℕ) (k v : ℕ) :
    (runRows step p).lookup k = some v → Good k v := by
  induction p using List.reverseRecOn generalizing k v with
  | nil => simp [runRows]
  | append_singleton p i ih =>
    rw [runRows, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (match step (runRows step p) i with
      | none => runRows step p
      | some r => r :: runRows step p).lookup k = some v → _
    cases e : step (runRows step p) i with
    | none => exact ih k v
    | some r =>
      obtain ⟨x,y⟩ := r
      by_cases h : x = k
      · subst x
        simpa [List.lookup] using (show y = v → Good k v from fun hy =>
          hy ▸ safe _ _ _ _ ih e)
      · simpa [List.lookup, show (k == x) = false from beq_eq_false_iff_ne.mpr (Ne.symm h)] using ih k v

include safe in
theorem rows_stable (p q : List ℕ) (k v : ℕ)
    (unique : ∀ u v, Good k u → Good k v → u = v) :
    (runRows step p).lookup k = some v →
    (runRows step (p ++ q)).lookup k = some v := by
  intro hp
  induction q using List.reverseRecOn with
  | nil => simpa using hp
  | append_singleton q i ih =>
    rw [← List.append_assoc]
    rw [runRows, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (match step (runRows step (p ++ q)) i with
      | none => runRows step (p ++ q)
      | some r => r :: runRows step (p ++ q)).lookup k = some v
    cases e : step (runRows step (p ++ q)) i with
    | none => exact ih
    | some r =>
      obtain ⟨x,y⟩ := r
      by_cases h : x = k
      · subst x
        have eq := unique y v (safe _ _ _ _ (rows_sound step Good safe _) e)
          (rows_sound step Good safe p k v hp)
        simp [List.lookup, eq]
      · simpa [List.lookup, show (k == x) = false from beq_eq_false_iff_ne.mpr (Ne.symm h)] using ih

end Q473Plus.Effect.Machine

namespace Q473Plus.Effect.Machine
def look (acc : List (ℕ × ℕ)) (xs : List ℕ) := xs.mapM (fun x => acc.lookup x)
theorem look_eq_some_iff (acc : List (ℕ × ℕ)) (xs ys : List ℕ) :
    look acc xs = some ys ↔ List.Forall₂ (fun x y => acc.lookup x = some y) xs ys := by
  unfold look
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys <;> cases h : acc.lookup x <;> simp [List.mapM_cons, h, Option.bind_eq_some_iff, ih, List.forall₂_cons, and_comm]

open Primrec in
theorem computable_look : Computable₂ look := by
  have step : Primrec₂ (fun (p : List (ℕ × ℕ) × List ℕ) (z : ℕ × Option (List ℕ)) =>
      (p.1.lookup z.1).bind fun y => z.2.map (List.cons y)) :=
    to₂ <| option_bind (listLookup.comp (fst.comp snd) (fst.comp fst)) <|
      to₂ <| option_map (snd.comp (snd.comp fst)) <|
        to₂ <| list_cons.comp (snd.comp fst) snd
  refine Primrec₂.to_comp ((to₂ (list_foldr snd (const (some ([] : List ℕ))) step)).of_eq ?_)
  intro acc xs
  unfold look
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.mapM_cons, ih]
    cases acc.lookup x <;> cases xs.mapM (fun x => acc.lookup x) <;> rfl

end Q473Plus.Effect.Machine


namespace Q473Plus.Effect.Machine

def firstCheck (ok : ℕ → ℕ → Bool) (x i : ℕ) : Bool :=
  ok x i && (List.range i).all (fun j => !(ok x j))

theorem firstCheck_iff (ok : ℕ → ℕ → Bool) (x i : ℕ) :
    firstCheck ok x i = true ↔ ok x i = true ∧ ∀ j < i, ok x j = false := by
  simp [firstCheck, List.all_eq_true]

theorem computable_firstCheck {ok : ℕ → ℕ → Bool} (hok : Computable₂ ok) :
    Computable₂ (firstCheck ok) := by
  have hall : Computable (fun p : ℕ × ℕ => (List.range p.2).all (fun j => !(ok p.1 j))) := by
    have hs : Computable₂ (fun (p : ℕ × ℕ) (s : ℕ × Bool) => s.2 && !(ok p.1 s.1)) :=
      Primrec.and.to_comp.comp (Computable.snd.comp Computable.snd)
        (Primrec.not.to_comp.comp (hok.comp (Computable.fst.comp Computable.fst)
          (Computable.fst.comp Computable.snd)))
    apply (Computable.nat_rec Computable.snd (Computable.const true) hs).of_eq
    rintro ⟨x,i⟩
    change Nat.rec true (fun j b => b && !(ok x j)) i = (List.range i).all (fun j => !(ok x j))
    induction i with
    | zero => simp
    | succ i ih => simp [List.range_succ, ih]
  exact Primrec.and.to_comp.comp (hok.comp Computable.fst Computable.snd) hall

end Q473Plus.Effect.Machine

namespace Q473Plus.Effect.Machine

def stepRow (ok : ℕ → ℕ → Bool) (request : ℕ → ℕ → ℕ × ℕ × List ℕ)
    (acc : List (ℕ × ℕ)) (r : ℕ) : Option (ℕ × ℕ) :=
  let x := r.unpair.1
  let i := r.unpair.2
  let t := request x i
  if firstCheck ok x i then (look acc t.2.2).map
    (fun ys => (x, arith t.1 (if t.1 = 0 then [t.2.1] else ys))) else none

open Computable in
theorem stepRow_computable {ok : ℕ → ℕ → Bool} {request : ℕ → ℕ → ℕ × ℕ × List ℕ}
    (ho : Computable₂ ok) (hr : Computable₂ request) : Computable₂ (stepRow ok request) := by
  have args : Primrec (fun p : (ℕ × ℕ × List ℕ) × List ℕ =>
      if p.1.1 = 0 then [p.1.2.1] else p.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0))
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.const [])) Primrec.snd
  have gate : Primrec (fun p : Bool × Option (ℕ × ℕ) => if p.1 then p.2 else none) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) Primrec.snd (Primrec.const none)
  have x : Computable (fun p : List (ℕ × ℕ) × ℕ => p.2.unpair.1) :=
    fst.comp (unpair.comp snd)
  have i : Computable (fun p : List (ℕ × ℕ) × ℕ => p.2.unpair.2) :=
    snd.comp (unpair.comp snd)
  have t := hr.comp x i
  have m := computable_look.comp fst (snd.comp (snd.comp t))
  have post : Computable₂ (fun (p : List (ℕ × ℕ) × ℕ) (ys : List ℕ) =>
      (p.2.unpair.1, arith (request p.2.unpair.1 p.2.unpair.2).1
        (if (request p.2.unpair.1 p.2.unpair.2).1 = 0 then
          [(request p.2.unpair.1 p.2.unpair.2).2.1] else ys))) :=
    pair (x.comp fst) (arith_computable.comp (fst.comp (t.comp fst))
      (args.to_comp.comp (pair (t.comp fst) snd)))
  exact gate.to_comp.comp (pair ((computable_firstCheck ho).comp x i) (option_map m post))

end Q473Plus.Effect.Machine

namespace Q473Plus.Effect.Machine


private theorem request_map {α : Type*} (enc v : α → ℕ) (acc : List (ℕ × ℕ)) (xs : List α)
    (h : ∀ a ∈ xs, acc.lookup (enc a) = some (v a)) :
    look acc (xs.map enc) = some (xs.map v) := by
  rw [look_eq_some_iff]
  induction xs with
  | nil => exact .nil
  | cons a xs ih => exact .cons (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

theorem request_look {α : Type*} (enc v : α → ℕ) (c : Candidate α) (acc : List (ℕ × ℕ))
    (h : match c with
      | .terminal _ => True
      | .projection _ b f => acc.lookup (enc b) = some (v b) ∧ ∀ j, acc.lookup (enc (f j)) = some (v (f j))) :
    look acc (candidateRequest enc c).2.2 = some (candidateRequest v c).2.2 := by
  cases c with
  | terminal d => rfl
  | projection n b f =>
    obtain ⟨hb,hf⟩ := h
    have he := request_map enc v acc (b :: List.ofFn f) (by
      intro a ha
      simp only [List.mem_cons, List.mem_ofFn] at ha
      rcases ha with rfl | ⟨j,rfl⟩
      · exact hb
      · exact hf j)
    simpa [candidateRequest, List.map_ofFn, Function.comp_def] using he

private theorem request_map_sound {α : Type*} (enc v : α → ℕ) (acc : List (ℕ × ℕ)) (xs : List α)
    (h : ∀ a y, acc.lookup (enc a) = some y → y = v a)
    (ys : List ℕ) (hs : look acc (xs.map enc) = some ys) : ys = xs.map v := by
  rw [look_eq_some_iff] at hs
  induction xs generalizing ys with
  | nil => cases hs; rfl
  | cons a xs ih =>
    cases hs with
    | cons hy ht => exact congrArg₂ List.cons (h a _ hy) (ih _ ht)

theorem request_sound {α : Type*} (enc v : α → ℕ) (c : Candidate α) (acc : List (ℕ × ℕ))
    (h : ∀ a y, acc.lookup (enc a) = some y → y = v a)
    (ys : List ℕ) (hs : look acc (candidateRequest enc c).2.2 = some ys) :
    ys = (candidateRequest v c).2.2 := by
  cases c with
  | terminal d => exact (Option.some.inj hs).symm
  | projection n b f =>
    have he := request_map_sound enc v acc (b :: List.ofFn f) h ys
    simp [List.map_ofFn, Function.comp_def] at he
    exact he hs

end Q473Plus.Effect.Machine


namespace Q473Plus.Effect.Machine

theorem trial_code (trial : ℕ → ℕ → Option ℕ) (htrial : Computable₂ trial)
    (v : ℕ → ℕ) (good : ℕ → Prop)
    (sound : ∀ x, good x → ∀ i y, trial x i = some y → y = v x)
    (complete : ∀ x, good x → ∃ i y, trial x i = some y) :
    ∃ code : Nat.Partrec.Code, ∀ x, good x → v x ∈ code.eval x := by
  obtain ⟨code, hcode⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (Partrec.rfindOpt htrial))
  refine ⟨code, ?_⟩
  intro x hx
  rw [hcode]
  have hd : (Nat.rfindOpt (trial x)).Dom := Nat.rfindOpt_dom.mpr (complete x hx)
  obtain ⟨i, hi⟩ := Nat.rfindOpt_spec (Part.get_mem hd)
  exact ⟨hd, sound x hx i _ hi⟩

end Q473Plus.Effect.Machine


namespace Q473Plus.Effect.Machine

theorem encoded_code {α : Type*} (enc : α → ℕ) (v : α → ℕ)
    (trial : ℕ → ℕ → Option ℕ) (htrial : Computable₂ trial)
    (sound : ∀ a i y, trial (enc a) i = some y → y = v a)
    (complete : ∀ a, ∃ i y, trial (enc a) i = some y) :
    ∃ code : Nat.Partrec.Code, ∀ a, v a ∈ code.eval (enc a) := by
  classical
  let value := fun x => if h : ∃ a, enc a = x then v h.choose else 0
  have agrees (a : α) : value (enc a) = v a := by
    have h : ∃ b, enc b = enc a := ⟨a, rfl⟩
    unfold value
    rw [dif_pos h]
    obtain ⟨i, y, hy⟩ := complete a
    exact (sound h.choose i y (by rw [h.choose_spec]; exact hy)).symm.trans (sound a i y hy)
  obtain ⟨code, hc⟩ := trial_code trial htrial value (fun x => ∃ a, enc a = x)
    (by
      rintro _ ⟨a, rfl⟩ i y hy
      exact (sound a i y hy).trans (agrees a).symm)
    (by
      rintro _ ⟨a, rfl⟩
      exact complete a)
  refine ⟨code, fun a => ?_⟩
  rw [← agrees a]
  exact hc (enc a) ⟨a, rfl⟩

end Q473Plus.Effect.Machine

namespace Q473Plus.Effect.Machine
theorem countFamilies_code {α : Type*} (dim : α → ℕ × ℕ)
    (read : α → ℕ → Candidate α) (verify : α → ℕ → Bool)
    (found : ∀ a, ∃ i, Candidate.accepts dim read verify a i = true)
    (enc : α → ℕ) (ok : ℕ → ℕ → Bool) (request : ℕ → ℕ → ℕ × ℕ × List ℕ)
    (ho : Computable₂ ok) (hr : Computable₂ request)
    (ok_eq : ∀ a i, ok (enc a) i = Candidate.accepts dim read verify a i)
    (req_eq : ∀ a i, request (enc a) i = candidateRequest enc (read a i)) :
    ∃ code : Nat.Partrec.Code, ∀ a,
      countFamilies dim (Candidate.searched dim read verify found) a ∈ code.eval (enc a) := by
  let v := countFamilies dim (Candidate.searched dim read verify found)
  let step := stepRow ok request
  let Good := fun k y => ∀ a, enc a = k → y = v a
  have eqv (a : α) (i : ℕ) (hi : firstCheck ok (enc a) i = true) :
      let t := request (enc a) i
      arith t.1 (if t.1 = 0 then [t.2.1] else (candidateRequest v (read a i)).2.2) = v a := by
    rw [req_eq]
    obtain ⟨yes,no⟩ := (firstCheck_iff ok _ _).mp hi
    simp only [ok_eq] at yes no
    exact (candidate_arith enc v (read a i)).trans
      (countFamilies_first dim read verify found a i yes no).symm
  have safe : ∀ acc i x y, (∀ k u, List.lookup k acc = some u → Good k u) →
      step acc i = some (x,y) → Good x y := by
    intro acc r x y prev hit a ha
    simp only [step,stepRow] at hit
    split at hit
    next h =>
      obtain ⟨ys,hys,e⟩ := Option.map_eq_some_iff.mp hit
      have key := (congrArg Prod.fst e).trans ha.symm
      change r.unpair.1 = enc a at key
      have val := congrArg Prod.snd e
      simp only [key,req_eq] at h hys val
      have hy := request_sound enc v (read a r.unpair.2) acc
        (fun b u hu => prev _ _ hu b rfl) ys hys
      rw [hy] at val
      have hh := eqv a r.unpair.2 h
      simp only [req_eq] at hh
      exact val.symm.trans hh
    next => contradiction
  let H := fun a p => (runRows step p).lookup (enc a) = some (v a)
  have stable : ∀ a p q, H a p → H a (p ++ q) := by
    intro a p q hp
    exact rows_stable step Good safe p q _ _
      (fun u w hu hw => (hu a rfl).trans (hw a rfl).symm) hp
  apply encoded_code enc v _ (runRows_lookup_computable (stepRow_computable ho hr))
  · intro a t y hy
    exact rows_sound step Good safe ((Encodable.decode (α := List ℕ) t).getD []) _ _ hy a rfl
  · intro a
    have ext := assemble dim read verify found H stable
    have complete : ∀ b p, ∃ q, H b (p ++ q) := by
      apply ext
      intro b i yes no p ih
      refine ⟨Nat.pair (enc b) i, row_hit step p _ _ _ ?_⟩
      have hi := (firstCheck_iff ok (enc b) i).mpr (by simp only [ok_eq]; exact ⟨yes,no⟩)
      have l := request_look enc v (read b i) (runRows step p) ih
      have h := eqv b i hi
      simp only [req_eq] at h
      simp only [step, stepRow, Nat.unpair_pair, hi, if_true, req_eq, l, Option.map_some, h]
    obtain ⟨p,hp⟩ := complete a []
    obtain ⟨t,ht⟩ := rows_decode_surjective p
    exact ⟨t,v a,by rw [ht]; exact hp⟩
end Q473Plus.Effect.Machine

