import Q473Plus.Effect.RunCandidate
import s04_1021_call_audit

namespace Q473.CE74.R1021.CandidateFuel

open Nat.Partrec.Code Q473Plus.Effect.Payload Encodable

def step (machine : Nat.Partrec.Code) (code k : ℕ) : Option ℕ :=
  match evaln k machine code with
  | none => some (k + 1)
  | some _ => none

def states (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => (k + 1) :: states (k + 1) n

theorem valid_states (machine : Nat.Partrec.Code) (code k n : ℕ)
    (early : ∀ j < k + n, evaln j machine code = none) :
    Valid (step machine code) k (states k n) (k + n) := by
  induction n generalizing k with
  | zero => simp [states, Valid]
  | succ n ih =>
    rw [states, Valid]
    constructor
    · simp [step, early k (by omega)]
    · rw [show k + n.succ = k + 1 + n by omega]
      apply ih
      exact fun j hj => early j (by omega)

variable {D E B : Type} {T : Type*} [Primcodable D] [Primcodable E] [Encodable B]
  (machine : Nat.Partrec.Code) (input : B → Option D) (output : B → E → Option T)

theorem unpack {v : ℕ} {q : T} (ok : runCandidate machine input output v = some q) :
    ∃ (tag r ans fuel : ℕ) (b : B) (x : D) (y : E),
      Nat.unpair v = (tag,r) ∧ Nat.unpair r = (ans,fuel) ∧
      decode tag = some b ∧ decode ans = some y ∧ input b = some x ∧
      output b y = some q ∧ evaln fuel machine (encode x) = some (encode y) := by
  unfold runCandidate at ok
  cases hv : Nat.unpair v with
  | mk tag r =>
    cases hr : Nat.unpair r with
    | mk ans fuel =>
      cases hb : decode (α := B) tag with
      | none => simp [hv, hr, hb] at ok
      | some b =>
        cases hy : decode (α := E) ans with
        | none => simp [hv, hr, hb, hy] at ok
        | some y =>
          cases hx : input b with
          | none => simp [hv, hr, hb, hy, hx] at ok
          | some x =>
            by_cases e : evaln fuel machine (encode x) = some (encode y)
            · refine ⟨tag, r, ans, fuel, b, x, y, rfl, ?_, hb, hy, hx, ?_, e⟩
              · exact hr
              · simpa [hv, hr, hb, hy, hx, e] using ok
            · simp [hv, hr, hb, hy, hx, e] at ok

theorem candidate_fuel_trace (solver : D →. E) (hc : Implements machine solver)
    (v : ℕ) (q : T) (ok : runCandidate machine input output v = some q) :
    ∃ (tag r ans fuel : ℕ) (b : B) (x : D) (y : E) (h : ℕ),
      Nat.unpair v = (tag,r) ∧ Nat.unpair r = (ans,fuel) ∧
      decode tag = some b ∧ decode ans = some y ∧ input b = some x ∧
      output b y = some q ∧ evaln fuel machine (encode x) = some (encode y) ∧
      h ≤ fuel ∧ (∀ j < h, evaln j machine (encode x) = none) ∧
      CallAudit.traceOK (step machine (encode x)) 0 (states 0 h) h = true ∧
      step machine (encode x) h = none ∧
      evaln h machine (encode x) = some (encode y) ∧ y ∈ solver x ∧
      ∀ (v' : ℕ) (q' : T) (b' : B),
        runCandidate machine input output v' = some q' →
        decode (Nat.unpair v').1 = some b' → input b' = some x →
        decode (Nat.unpair (Nat.unpair v').2).1 = some y := by
  obtain ⟨tag,r,ans,fuel,b,x,y,hv,hr,hb,hy,hx,hout,ef⟩ := unpack machine input output ok
  have hit : ∃ k, evaln k machine (encode x) = some (encode y) := ⟨fuel,ef⟩
  let h := Nat.find hit
  have eh : evaln h machine (encode x) = some (encode y) := Nat.find_spec hit
  have early : ∀ j < h, evaln j machine (encode x) = none := by
    intro j hj
    cases ej : evaln j machine (encode x) with
    | none => rfl
    | some z =>
      have ez : z = encode y :=
        Part.mem_unique (evaln_sound (k := j) ej) (evaln_sound (k := h) eh)
      exact False.elim (Nat.find_min hit hj (ej.trans (congrArg some ez)))
  have mem : y ∈ solver x := (hc x y).mp (evaln_sound (k := h) eh)
  refine ⟨tag,r,ans,fuel,b,x,y,h,hv,hr,hb,hy,hx,hout,ef,Nat.find_min' hit ef,
    early,?_,?_,eh,mem,?_⟩
  · apply (CallAudit.trace_spec _ _ _ _).mpr
    simpa only [Nat.zero_add] using
      valid_states machine (encode x) 0 h (by simpa only [Nat.zero_add] using early)
  · simp [step, eh]
  · intro v' q' b' ok' db' ix'
    obtain ⟨t,s,u,k,c,w,z,ht,hs,dc,dz,iw,_,ek⟩ := unpack machine input output ok'
    rw [ht] at db'
    have hcb : c = b' := Option.some.inj (dc.symm.trans db')
    subst c
    have hw : w = x := Option.some.inj (iw.symm.trans ix')
    subst w
    have hz : z = y := Part.mem_unique ((hc x z).mp (evaln_sound (k := k) ek)) mem
    rw [ht]
    change decode (Nat.unpair s).1 = some y
    rw [hs, ← hz]
    exact dz

end Q473.CE74.R1021.CandidateFuel
