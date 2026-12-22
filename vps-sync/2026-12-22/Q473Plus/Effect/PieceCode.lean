import Q473Plus.Effect.PiecewiseCount
import Q473Plus.Effect.MachineCount
import Q473Plus.Effect.Family

namespace Q473Plus.Effect.Machine
variable {C : Type*}

def evalPartial (v : C → Option ℕ) : Strata C → Option ℕ
  | .finite d => some d
  | .recurse b => v b
  | .add p q => (evalPartial v p).bind (fun x => (evalPartial v q).map (fun y => arith 1 [x,y]))
  | .cover d p => (evalPartial v p).map (fun x => arith 2 [d,x])
  | .power n b f => ((b :: List.ofFn (fun i : Fin n => f i)).mapM v).map (arith 3)

private theorem arith_power (w : C → ℕ) (n : ℕ) (b : C) (f : ℕ → C) :
    arith 3 ((b :: List.ofFn (fun i : Fin n => f i)).map w) =
      (Strata.power n b f).evaluate w := by
  simp only [List.map_cons, List.map_ofFn, Strata.evaluate, arith, show (3 : ℕ) ≠ 0 by decide,
    show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide, ite_false,
    List.headD_cons, List.tail_cons, List.length_ofFn]
  apply projectionBound_congr
  intro i hi
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp

private theorem args_sound (v : C → Option ℕ) (w : C → ℕ)
    (h : ∀ c y, v c = some y → y = w c) (xs : List C) (ys : List ℕ)
    (e : xs.mapM v = some ys) : ys = xs.map w := by
  induction xs generalizing ys with
  | nil => simpa using e.symm
  | cons x xs ih =>
    cases a : v x with
    | none => simp [List.mapM_cons,a] at e
    | some z =>
      cases b : xs.mapM v with
      | none => simp [List.mapM_cons,a,b] at e
      | some zs =>
        simp [List.mapM_cons,a,b] at e
        rw [← e, h x z a, ih zs b, List.map_cons]

theorem evalPartial_sound (v : C → Option ℕ) (w : C → ℕ)
    (h : ∀ c y, v c = some y → y = w c) (p : Strata C) (y : ℕ) :
    evalPartial v p = some y → y = p.evaluate w := by
  induction p generalizing y with
  | finite d => simp [evalPartial, Strata.evaluate, eq_comm]
  | recurse b => exact h b y
  | add p q hp hq =>
    rw [evalPartial]
    cases a : evalPartial v p with
    | none => simp
    | some x =>
      cases b : evalPartial v q with
      | none => simp
      | some z =>
        intro e
        exact (Option.some.inj e.symm).trans (by rw [hp x a, hq z b]; rfl)
  | cover d p hp =>
    rw [evalPartial]
    cases a : evalPartial v p with
    | none => simp
    | some x =>
      intro e
      exact (Option.some.inj e.symm).trans (by rw [hp x a]; rfl)
  | power n b f =>
    rw [evalPartial]
    cases a : (b :: List.ofFn (fun i : Fin n => f i)).mapM v with
    | none => simp
    | some xs =>
      intro e
      have e' : y = arith 3 xs := Option.some.inj e.symm
      rw [e', args_sound v w h _ xs a, arith_power]

theorem evalPartial_total (w : C → ℕ) (p : Strata C) :
    evalPartial (fun c => some (w c)) p = some (p.evaluate w) := by
  induction p with
  | finite => rfl
  | recurse => rfl
  | add p q hp hq => rw [evalPartial, hp, hq]; rfl
  | cover d p hp => rw [evalPartial, hp]; rfl
  | power n b f =>
    have aux (xs : List C) : xs.mapM (fun c => some (w c)) = some (xs.map w) := by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [List.mapM_cons, ih]
    rw [evalPartial, aux, Option.map_some, arith_power]

end Q473Plus.Effect.Machine
namespace Q473Plus.Effect.Machine
variable {C : Type*}
def support : Strata C → List C
  | .finite _ => []
  | .recurse b => [b]
  | .add p q => support p ++ support q
  | .cover _ p => support p
  | .power n b f => b :: List.ofFn (fun i : Fin n => f i)

theorem support_congr (v w : C → Option ℕ) (p : Strata C)
    (h : ∀ c ∈ support p, v c = w c) : evalPartial v p = evalPartial w p := by
  induction p with
  | finite => rfl
  | recurse b => exact h b (by simp [support])
  | add p q l r =>
    rw [evalPartial,evalPartial,l (fun c hc => h c (by simp [support,hc])),
      r (fun c hc => h c (by simp [support,hc]))]
  | cover d p ih => rw [evalPartial,evalPartial,ih h]
  | power n b f =>
    have aux (xs : List C) (he : ∀ c ∈ xs, v c = w c) : xs.mapM v = xs.mapM w := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [List.mapM_cons,List.mapM_cons,he x (by simp),ih (fun c hc => he c (by simp [hc]))]
    rw [evalPartial,evalPartial,aux (b :: List.ofFn (fun i : Fin n => f i)) h]

theorem join_support (xs : List C) (H : C → List ℕ → Prop)
    (stable : ∀ c p q, H c p → H c (p ++ q))
    (each : ∀ c p, ∃ q, H c (p ++ q)) (p : List ℕ) :
    ∃ q, ∀ c ∈ xs, H c (p ++ q) := by
  induction xs generalizing p with
  | nil => exact ⟨[],by simp⟩
  | cons b xs ih =>
    obtain ⟨s,hs⟩ := each b p
    obtain ⟨t,ht⟩ := ih (p ++ s)
    refine ⟨s ++ t,?_⟩
    rw [← List.append_assoc]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | h
    · exact stable _ _ _ hs
    · exact ht c h

end Q473Plus.Effect.Machine


namespace Q473Plus.Effect.Machine
variable {α : Type*}
theorem piece_code (dim : α → ℕ × ℕ) (split : ∀ a, Strata (Smaller dim a))
    (enc : α → ℕ) (run : List (ℕ × ℕ) → ℕ → Option ℕ)
    (hc : Computable₂ run)
    (eqn : ∀ acc a, run acc (enc a) =
      evalPartial (fun b : Smaller dim a => acc.lookup (enc b.val)) (split a)) :
    ∃ code : Nat.Partrec.Code, ∀ a, countFamilies dim split a ∈ code.eval (enc a) := by
  let step := fun acc i => (run acc i).map (fun y => (i,y))
  have hs : Computable₂ step := by
    open Computable in
      exact (Computable.option_casesOn (hc.comp fst snd) (const none)
        (g := fun p y => some (p.2,y))
        (Computable.option_some.comp ((snd.comp fst).pair snd)).to₂).to₂.of_eq
          (by intro acc; dsimp only [step]; cases run acc.1 acc.2 <;> rfl)
  let v := countFamilies dim split
  let Good := fun k y => ∀ a, enc a = k → y = v a
  have safe : ∀ acc i x y, (∀ k u, List.lookup k acc = some u → Good k u) →
      step acc i = some (x,y) → Good x y := by
    intro acc i x y prev hit a ha
    obtain ⟨u,hu,e⟩ := Option.map_eq_some_iff.mp hit
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [← ha,eqn] at hu
    exact (evalPartial_sound _ (fun b : Smaller dim a => v b.val)
      (fun b z hz => prev _ _ hz b.val rfl) (split a) _ hu).trans
        (countFamilies_unfold dim split a).symm
  let H := fun a p => (runRows step p).lookup (enc a) = some (v a)
  have stable : ∀ a p q, H a p → H a (p ++ q) := by
    intro a p q hp
    exact rows_stable step Good safe p q _ _
      (fun u w hu hw => (hu a rfl).trans (hw a rfl).symm) hp
  apply encoded_code enc v _ (runRows_lookup_computable hs)
  · intro a t y hy
    exact rows_sound step Good safe ((Encodable.decode (α := List ℕ) t).getD []) _ _ hy a rfl
  · intro a
    have complete : ∀ b p, ∃ q, H b (p ++ q) := by
      suffices ∀ b, (fun x (_ : ℕ) => ∀ p, ∃ q, H x (p ++ q)) b (countFamilies dim split b) from this
      intro b
      apply familyBound_correct dim (fun x recBound => (split x).evaluate (fun c => recBound c.val c.property)) (fun x _ => ∀ p, ∃ q, H x (p ++ q)) _ b
      intro x recBound ih p
      obtain ⟨s,hs⟩ := join_support (support (split x)) (fun c => H c.val)
        (fun c => stable c.val) (fun c => ih c.val c.property) p
      refine ⟨s ++ [enc x],?_⟩
      rw [← List.append_assoc]
      apply row_hit
      have hh := support_congr (fun c : Smaller dim x => (runRows step (p ++ s)).lookup (enc c.val))
        (fun c => some (v c.val)) (split x) hs
      rw [evalPartial_total] at hh
      have hv : (split x).evaluate (fun c => v c.val) = v x := (countFamilies_unfold dim split x).symm
      simp only [step,eqn,hh,hv,Option.map_some]
    obtain ⟨p,hp⟩ := complete a []
    obtain ⟨t,ht⟩ := rows_decode_surjective p
    exact ⟨t,v a,by rw [ht]; exact hp⟩
end Q473Plus.Effect.Machine

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
theorem handles.machine {K : Type} [Field K] {P : Ranked K → Prop}
    (split : ∀ a, Strata (Smaller (measure P) a))
    (valid : ∀ a, handles a a.val.family (split a))
    (enc : Subtype P → ℕ) (run : List (ℕ × ℕ) → ℕ → Option ℕ)
    (hc : Computable₂ run)
    (eqn : ∀ acc a, run acc (enc a) =
      Machine.evalPartial (fun b : Smaller (measure P) a => acc.lookup (enc b.val)) (split a)) :
    ∃ code : Nat.Partrec.Code, ∀ a, ∃ n : ℕ, n ∈ code.eval (enc a) ∧
       Q473Plus.Effect.Degree.familyBound a.val.family n := by
  obtain ⟨code,h⟩ := Machine.piece_code (measure P) split enc run hc eqn
  exact ⟨code,fun a => ⟨_,h a,handles.count split valid a⟩⟩
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
