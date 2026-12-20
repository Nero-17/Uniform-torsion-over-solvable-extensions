import Q473TateFiber7

namespace Q473Plus.Cad.Fiber7
open Q473.ITateProd

theorem levelOne_surjective {M : Type*} [AddCommGroup M]
    (div3 : Function.Surjective (fun x : M => (3 : ℕ) • x)) :
    Function.Surjective (fun x : compatible 3 M => x.val 1) := by
  intro a
  choose lift hlift using div3
  have ha : (3 : ℕ) • a.val = 0 := by simpa using a.property
  let tail : ℕ → M := Nat.rec (motive := fun _ => M) a.val (fun _ y => lift y)
  let seq : ℕ → M := fun n => Nat.casesOn (motive := fun _ => M) n 0 tail
  have hseq : ∀ n : ℕ, (3 : ℕ) • seq (n+1) = seq n := by
    intro n
    cases n with
    | zero => exact ha
    | succ n => exact hlift (tail n)
  let t : tower ℤ 3 M := ⟨seq, rfl, hseq⟩
  exact ⟨(identify 3 ℤ).symm t, Subtype.ext rfl⟩

theorem towerOne_surjective (R : Type*) [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M]
    (div3 : Function.Surjective (fun x : M => (3 : ℕ) • x)) :
    Function.Surjective (fun x : tower R 3 M => ((identify 3 R).symm x).val 1) := by
  intro a
  obtain ⟨x, hx⟩ := levelOne_surjective div3 a
  refine ⟨identify 3 R x, ?_⟩
  change ((identify 3 R).symm (identify 3 R x)).val 1 = a
  rw [Equiv.symm_apply_apply]
  exact hx

end Q473Plus.Cad.Fiber7
