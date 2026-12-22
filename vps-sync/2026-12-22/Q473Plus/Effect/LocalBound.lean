import Q473Plus.Effect.PieceCode
namespace Q473Plus.Effect
open Machine
variable {C : Type*}

theorem Represents.le_on_support {occ : C → ℕ → Prop} {p : Strata C} {k : ℕ}
    (h : Represents occ p k) (w : C → ℕ)
    (ih : ∀ c ∈ support p, ∀ j, occ c j → j ≤ w c) : k ≤ p.evaluate w := by
  induction h with
  | finite h => exact h
  | recurse h => exact ih _ (by simp [support]) _ h
  | add _ _ h hl hr =>
    exact h.trans (Nat.add_le_add (hl (fun c hc => ih c (List.mem_append_left _ hc)))
      (hr (fun c hc => ih c (List.mem_append_right _ hc))))
  | @cover d p k parts _ h hp =>
    apply h.trans
    calc
      _ ≤ ∑ _i : Fin d, p.evaluate w := Finset.sum_le_sum (fun i _ => hp i ih)
      _ = _ := by simp [Strata.evaluate]
  | @power n b f s op base fibres top =>
    apply fibrePower_count s op (w b) n (fun i => w (f i))
      (fun h => ih b (by simp [support]) _ (base h)) _ top
    intro xs hx ho
    obtain ⟨bad,hb,hs⟩ := fibres xs hx ho
    have mem : f xs.length ∈ support (.power n b f) :=
      List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨⟨xs.length,hx⟩,rfl⟩)
    exact ⟨bad,ih _ mem _ hb,hs⟩

private theorem lookup_all (v : C → Option ℕ) (xs : List C) (ys : List ℕ)
    (h : xs.mapM v = some ys) : ∀ c ∈ xs, ∃ m, v c = some m := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases a : v x with
    | none => simp [a] at h
    | some m =>
      cases b : xs.mapM v with
      | none => simp [a,b] at h
      | some ms =>
        intro c hc
        rcases List.mem_cons.mp hc with rfl | he
        · exact ⟨m,a⟩
        · exact ih ms b c he

theorem Machine.evalPartial_reads (v : C → Option ℕ) (p : Strata C) {y : ℕ}
    (h : evalPartial v p = some y) : ∀ c ∈ support p, ∃ m, v c = some m := by
  induction p generalizing y with
  | finite => simp [support]
  | recurse b =>
    intro c hc
    have e : c = b := by simpa [support] using hc
    subst c
    exact ⟨y,h⟩
  | add p q l r =>
    rw [evalPartial] at h
    cases a : evalPartial v p with
    | none => simp [a] at h
    | some x =>
      cases b : evalPartial v q with
      | none => simp [a,b] at h
      | some z =>
        intro c hc
        exact (List.mem_append.mp hc).elim (l a c) (r b c)
  | cover d p ih =>
    rw [evalPartial] at h
    cases a : evalPartial v p with
    | none => simp [a] at h
    | some x => exact ih a
  | power n b f =>
    rw [evalPartial] at h
    cases a : (b :: List.ofFn (fun i : Fin n => f i)).mapM v with
    | none => simp [a] at h
    | some xs => exact lookup_all v _ xs a

theorem Represents.le_evalPartial {occ : C → ℕ → Prop} {p : Strata C} {k y : ℕ}
    (h : Represents occ p k) (v : C → Option ℕ) (run : evalPartial v p = some y)
    (valid : ∀ c ∈ support p, ∀ m, v c = some m → ∀ j, occ c j → j ≤ m) : k ≤ y := by
  let w := fun c => (v c).getD 0
  rw [evalPartial_sound v w (fun c m e => by simp [w,e]) p y run]
  apply h.le_on_support w
  intro c hc j hj
  obtain ⟨m,e⟩ := evalPartial_reads v p run c hc
  simpa [w,e] using valid c hc m e j hj

namespace Payload.GeometricFamily.Ranked
theorem handles.local_bound {K : Type} [Field K] {P : Ranked K → Prop} {a : Subtype P}
    {F : GeometricFamily K} {p : Strata (Smaller (measure P) a)} {y : ℕ}
    (h : handles a F p) (v : Smaller (measure P) a → Option ℕ)
    (run : evalPartial v p = some y)
    (valid : ∀ c ∈ support p, ∀ m, v c = some m → Degree.familyBound c.val.val.family m) :
    Degree.familyBound F y := by
  classical
  intro b hb
  have bd (s : Finset (F.points b)) : s.card ≤ y := by
    apply (h _ (F.sample hb s Subtype.val Subtype.val_injective)).le_evalPartial v run
    intro c hc m e j hj
    rcases hj with rfl | ⟨z,hz,⟨emb⟩⟩
    · exact Nat.zero_le _
    obtain ⟨fin,le⟩ := valid c hc m e z hz
    letI := fin
    exact (by simpa using Nat.card_le_card_of_injective emb emb.injective :
      j ≤ Nat.card (c.val.val.family.points z)).trans le
  have fin : Finite (F.points b) := by
    by_contra hf
    let : Infinite (F.points b) := ⟨hf⟩
    obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq (F.points b) (y+1)
    exact (Nat.not_succ_le_self _) (hs ▸ bd s)
  let := Fintype.ofFinite (F.points b)
  exact ⟨fin,by simpa [Nat.card_eq_fintype_card] using bd Finset.univ⟩
#print axioms handles.local_bound
end Payload.GeometricFamily.Ranked
end Q473Plus.Effect
