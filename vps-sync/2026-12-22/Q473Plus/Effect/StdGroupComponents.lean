import Mathlib

namespace Q473Plus.Effect.Atlas.Query
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Finite B] {D : ℕ}

theorem std_group_components (p : A →+ B) (onto : Function.Surjective p)
    (bound : Nat.card B ≤ D)
    (sur : Function.Surjective (fun a : A => D.factorial • a)) :
    Subsingleton B := by
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (Nat.card_pos (α := B)) bound
  have zero (b : B) : b = 0 := by
    obtain ⟨a,rfl⟩ := onto b
    obtain ⟨x,hx⟩ := sur a
    change D.factorial • x = a at hx
    rw [← hx,map_nsmul,hm,mul_comm,mul_smul]
    rw [show Nat.card B • p x = 0 from card_nsmul_eq_zero',smul_zero]
  exact ⟨fun b c => (zero b).trans (zero c).symm⟩

theorem std_group_components_iff (p : A →+ B) (onto : Function.Surjective p)
    (bound : Nat.card B ≤ D)
    (divisible : Subsingleton B → ∀ n : ℕ, 0 < n →
      Function.Surjective (fun a : A => n • a)) :
    Subsingleton B ↔ Function.Surjective (fun a : A => D.factorial • a) :=
  ⟨fun h => divisible h _ (Nat.factorial_pos _),std_group_components p onto bound⟩

theorem factorial_surj_of_each {A : Type} [AddCommGroup A] (D : ℕ)
    (h : ∀ i : Fin D, Function.Surjective fun a : A => (i.val+1) • a) :
    Function.Surjective fun a : A => D.factorial • a := by
  induction D with
  | zero =>
    intro a
    exact ⟨a,by simp⟩
  | succ d ih =>
    intro a
    obtain ⟨b,hb⟩ := h (Fin.last d) a
    obtain ⟨c,hc⟩ := ih (fun i => h i.castSucc) b
    change (d+1) • b = a at hb
    change d.factorial • c = b at hc
    refine ⟨c,?_⟩
    change (d+1).factorial • c = a
    rw [Nat.factorial_succ,mul_smul,hc,hb]

end Q473Plus.Effect.Atlas.Query

