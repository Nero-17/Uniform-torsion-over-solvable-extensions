import Mathlib

namespace Q473.Primary18030

private theorem primaryMul (G : Type*) [CommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] :
    let q := p ^ (Nat.card G).factorization p
    let m := Nat.card G / q
    Set.range (fun x : G => x ^ m) = {x : G | x ^ q = 1} ∧
      Nat.card (Set.range (fun x : G => x ^ m)) = q := by
  let P : Sylow p G := Classical.arbitrary _
  let q := p ^ (Nat.card G).factorization p
  let m := Nat.card G / q
  have hq : Nat.card P = q := P.card_eq_multiplicity
  have hm : m = P.index := by
    change Nat.card G / q = P.index
    rw [← hq, ← P.1.card_mul_index, Nat.mul_div_cancel_left _ Nat.card_pos]
  have cop : m.Coprime q := by
    rw [hm, ← hq]
    exact P.card_coprime_index.symm
  have sub : Set.range (fun x : G => x ^ m) ⊆ (P.1 : Set G) := by
    rintro _ ⟨x, rfl⟩
    rw [hm]
    exact P.1.pow_index_mem x
  have kill : (P.1 : Set G) ⊆ {x : G | x ^ q = 1} := by
    intro x hx
    change x ^ q = 1
    rw [← hq]
    exact congrArg (fun t : P => (t : G))
      (pow_card_eq_one' (x := (⟨x, hx⟩ : P)))
  have back : {x : G | x ^ q = 1} ⊆ Set.range (fun x : G => x ^ m) := by
    intro x hx
    have h : orderOf x ∣ q := orderOf_dvd_of_pow_eq_one hx
    obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime (cop.of_dvd_right h)
    refine ⟨x ^ k, ?_⟩
    change (x ^ k) ^ m = x
    rw [← pow_mul, Nat.mul_comm k m, pow_mul]
    exact hk
  have eq := Set.Subset.antisymm sub (kill.trans back)
  exact ⟨Set.Subset.antisymm (sub.trans kill) back, (congrArg (fun S : Set G => Nat.card S) eq).trans hq⟩

theorem primaryCard (H : Type*) [AddCommGroup H] [Finite H]
    (p : ℕ) [Fact p.Prime] :
    let a := (Nat.card H).factorization p
    let m := Nat.card H / p ^ a
    Set.range (fun x : H => m • x) = {x : H | (p ^ a) • x = 0} ∧
      Nat.card (Set.range (fun x : H => m • x)) = p ^ a := by
  exact primaryMul (Multiplicative H) p

end Q473.Primary18030
