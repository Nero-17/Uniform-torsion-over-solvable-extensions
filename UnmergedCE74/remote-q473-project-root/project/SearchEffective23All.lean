import SearchEffective23Prefix
import SearchEffective23Witness

namespace SearchEffective23Min
open Q473Plus.Effect.Payload

def prefixAll23 (p : ℕ → ℕ → Bool) (x k : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun v prev => cond (p x v) prev false) k

open Computable in
theorem prefixAll23_computable {p : ℕ → ℕ → Bool} (h : Computable₂ p) :
    Computable₂ (prefixAll23 p) := by
  refine Computable.nat_rec (f := fun a : ℕ × ℕ => a.2) (g := fun _ => true)
    (h := fun a q => cond (p a.1 q.1) q.2 false) snd (const true) ?_
  unfold Computable₂
  exact Computable.cond (h.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd) (const false)

theorem prefixAll23_spec (p : ℕ → ℕ → Bool) (x k : ℕ) :
    prefixAll23 p x k = true ↔ ∀ i < k, p x i = true := by
  induction k with
  | zero => simp [prefixAll23]
  | succ k ih =>
    change cond (p x k) (prefixAll23 p x k) false = true ↔ _
    cases e : p x k with
    | false =>
      exact ⟨by simp, fun h => by simpa [e] using h k (Nat.lt_succ_self k)⟩
    | true =>
      change prefixAll23 p x k = true ↔ _
      rw [ih]
      constructor
      · intro h i hi
        rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
        · exact e
        · exact h i lt
      · exact fun h i hi => h i (Nat.lt_succ_of_lt hi)

theorem numberedAll23_computable {r : ℕ → ℕ} {p : ℕ → ℕ → Bool}
    (hr : Computable r) (hp : Computable₂ p)
    {J : ℕ → Type} (num : ∀ x, Fin (r x) ≃ J x) (check : ∀ x, J x → Bool)
    (same : ∀ x (i : Fin (r x)), p x i.val = check x (num x i)) :
    Computable (fun x => ((List.finRange (r x)).map (num x)).all (check x)) := by
  have eq : (fun x => ((List.finRange (r x)).map (num x)).all (check x)) =
      fun x => prefixAll23 p x (r x) := by
    funext x
    letI := Fintype.ofEquiv (Fin (r x)) (num x)
    apply Bool.eq_iff_iff.mpr
    rw [numberedAll23, prefixAll23_spec]
    constructor
    · intro h i hi
      exact (same x ⟨i,hi⟩).trans (h _)
    · intro h j
      obtain ⟨i,rfl⟩ := (num x).surjective j
      exact (same x i).symm.trans (h i.val i.isLt)
  rw [eq]
  exact (prefixAll23_computable hp).comp Computable.id hr

#print axioms numberedAll23_computable
end SearchEffective23Min
