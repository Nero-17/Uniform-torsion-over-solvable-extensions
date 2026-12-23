import Mathlib

namespace Q473.CE74.SatReduce

variable (E : Type*) [AddCommGroup E]

def multiples (p : ℕ) : Submodule ℤ E where
  carrier := {x | ∃ y : E, (p : ℤ) • y = x}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, smul_add (p : ℤ) a b⟩
  smul_mem' := by
    rintro c _ ⟨a, rfl⟩
    exact ⟨c • a, smul_comm (p : ℤ) c a⟩

variable {E} (p : ℕ) (O : Submodule ℤ E)

theorem sat_inter (hp : p.Prime)
    (sat : ∀ (n : ℤ), n ≠ 0 → ∀ x : E, n • x ∈ O → x ∈ O) :
    (multiples E p).comap O.subtype = multiples O p := by
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨y, hy⟩
    change (p : ℤ) • y = (x : E) at hy
    have hn : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hyO := sat p hn y (by rw [hy]; exact x.property)
    exact ⟨⟨y, hyO⟩, Subtype.ext hy⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(y : E), rfl⟩

noncomputable def reduce :
    (O ⧸ multiples O p) →ₗ[ℤ] (E ⧸ multiples E p) :=
  (multiples O p).mapQ (multiples E p) O.subtype (by
    rintro _ ⟨y, rfl⟩
    exact ⟨(y : E), rfl⟩)

theorem reduce_mk (x : O) :
    reduce p O ((multiples O p).mkQ x) = (multiples E p).mkQ (x : E) := rfl

theorem reduce_injective (hp : p.Prime)
    (sat : ∀ (n : ℤ), n ≠ 0 → ∀ x : E, n • x ∈ O → x ∈ O) :
    Function.Injective (reduce p O) := by
  intro a b h
  have hz : reduce p O (a - b) = 0 := by rw [map_sub, h, sub_self]
  apply sub_eq_zero.mp
  obtain ⟨x, hx⟩ := (multiples O p).mkQ_surjective (a - b)
  rw [← hx] at hz ⊢
  rw [reduce_mk] at hz
  have hm : (x : E) ∈ LinearMap.ker (multiples E p).mkQ := hz
  rw [Submodule.ker_mkQ] at hm
  have hxO : x ∈ (multiples E p).comap O.subtype := hm
  rw [sat_inter p O hp sat] at hxO
  change x ∈ LinearMap.ker (multiples O p).mkQ
  rw [Submodule.ker_mkQ]
  exact hxO

end Q473.CE74.SatReduce
