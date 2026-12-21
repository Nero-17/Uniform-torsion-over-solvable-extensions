import Mathlib

namespace Q473.Volume

theorem transverse_coset_cycle {L : Type*} [AddCommGroup L]
    (H : AddSubgroup L) (v : L) (x : L ⧸ H) {e : ℕ} (he : 0 < e)
    (period : ∀ y : L ⧸ H, ∀ n : ℕ,
      (fun z : L ⧸ H => z + QuotientAddGroup.mk v)^[n] y = y ↔ e ∣ n) :
    ∃ b : Fin e ≃ Set.range (fun n : ℕ =>
        (fun z : L ⧸ H => z + QuotientAddGroup.mk v)^[n] x),
      (∀ i, (b i).val = (fun z : L ⧸ H => z + QuotientAddGroup.mk v)^[i.val] x) ∧
      ∀ i, (b ⟨(i.val + 1) % e, Nat.mod_lt _ he⟩).val =
        (b i).val + QuotientAddGroup.mk v := by
  let f : (L ⧸ H) → (L ⧸ H) := fun z => z + QuotientAddGroup.mk v
  have reduce (n : ℕ) : f^[n % e] x = f^[n] x := by
    calc
      _ = f^[n % e] (f^[e * (n / e)] x) :=
        congrArg (f^[n % e]) ((period x _).mpr (dvd_mul_right e (n / e))).symm
      _ = f^[n] x := by rw [← Function.iterate_add_apply, Nat.mod_add_div]
  have le_unique (i j : Fin e) (hij : i.val ≤ j.val)
      (h : f^[i.val] x = f^[j.val] x) : i = j := by
    have hd : e ∣ j.val - i.val := by
      apply (period (f^[i.val] x) _).mp
      change f^[j.val - i.val] (f^[i.val] x) = f^[i.val] x
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij, h]
    apply Fin.ext
    by_contra hn
    have hle := Nat.le_of_dvd (show 0 < j.val - i.val by omega) hd
    omega
  let a : Fin e → Set.range (fun n : ℕ => f^[n] x) :=
    fun i => ⟨f^[i.val] x, i.val, rfl⟩
  have ha : Function.Bijective a := by
    constructor
    · intro i j h
      have hij : f^[i.val] x = f^[j.val] x := congrArg Subtype.val h
      rcases le_total i.val j.val with hle | hle
      · exact le_unique i j hle hij
      · exact (le_unique j i hle hij.symm).symm
    · rintro ⟨_, n, rfl⟩
      exact ⟨⟨n % e, Nat.mod_lt _ he⟩, Subtype.ext (reduce n)⟩
  refine ⟨Equiv.ofBijective a ha, fun _ => rfl, ?_⟩
  intro i
  change f^[(i.val + 1) % e] x = f (f^[i.val] x)
  rw [reduce, Function.iterate_succ_apply']

end Q473.Volume
