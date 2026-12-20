import SearchRules
import Q473Plus.Effect.LocalTree

namespace Q473Plus.Effect.FiniteProof
open Machine Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
variable {α : Type} [DecidableEq α] [Encodable α]
    (parse : ℕ → Option (α × List (Strata α)))

theorem family_result {K : Type} [Field K] (F : GeometricFamily K)
    (occurs : α → ℕ → Prop)
    (localCheck : ∀ j a ps, parse j = some (a,ps) → ∀ k, occurs a k →
      ∃ p ∈ ps, Represents (fun c m => m = 0 ∨ occurs c m) p k)
    (a : α) (h : ∃ n, Derives (readPlans parse) (a,n))
    (root : ∀ k, F.occurs k → occurs a k) :
    Degree.familyBound F (bound (readPlans parse) a h).val := by
  classical
  intro b hb
  have bd (s : Finset (F.points b)) : s.card ≤ (bound (readPlans parse) a h).val :=
    checkedPlans parse occurs localCheck a h _ (root _ (F.sample hb s Subtype.val Subtype.val_injective))
  have fin : Finite (F.points b) := by
    by_contra hf
    let : Infinite (F.points b) := ⟨hf⟩
    obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq (F.points b) ((bound (readPlans parse) a h).val+1)
    exact (Nat.not_succ_le_self _) (hs ▸ bd s)
  let := Fintype.ofFinite (F.points b)
  exact ⟨fin,by simpa [Nat.card_eq_fintype_card] using bd Finset.univ⟩

theorem tree_terminates {K : Type} [Field K] (labels : Ranked K → α → Prop)
    (emit : ∀ (a : Ranked K) (x : α), labels a x →
      ∀ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩),
      handles ⟨a,trivial⟩ a.family p →
      ∃ j ps, parse j = some (x,ps) ∧
        ∀ y ∈ ps.flatMap support, ∃ c ∈ support p, labels c.val.val y)
    {a : Ranked K} {m : ℕ} (t : Tree a m) :
    ∀ x, labels a x → ∃ n, Derives (readPlans parse) (x,n) := by
  induction t with
  | node a p h v m run _ ih =>
    intro x hx
    obtain ⟨j,ps,ok,back⟩ := emit a x hx p h
    apply joinPlans parse j x ps ok
    intro y hy
    obtain ⟨c,hc,e⟩ := back y hy
    obtain ⟨n,hn⟩ := evalPartial_reads v p run c hc
    exact ih c hc n hn y e

#print axioms family_result
#print axioms tree_terminates
end Q473Plus.Effect.FiniteProof
