import Mathlib

namespace Q473.Largest2650

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

def IsIdeal (N : Submodule R L) : Prop :=
  ∀ (a b : L), b ∈ N → ⁅a, b⁆ ∈ N

noncomputable def core (H : LieSubalgebra R L) : Submodule R L :=
  sSup {N : Submodule R L | N ≤ H.toSubmodule ∧ IsIdeal N}

variable (H : LieSubalgebra R L)

lemma inside : core H ≤ H.toSubmodule :=
  sSup_le fun _ h => h.1

lemma greatest (N : Submodule R L) (h : N ≤ H.toSubmodule) (hi : IsIdeal N) :
    N ≤ core H :=
  le_sSup (s := {M : Submodule R L | M ≤ H.toSubmodule ∧ IsIdeal M}) ⟨h, hi⟩

lemma ideal_core : IsIdeal (core H) := by
  intro a
  let f : L →ₗ[R] L :=
    { toFun := fun b => ⁅a, b⁆
      map_add' := fun b c => lie_add a b c
      map_smul' := fun r b => lie_smul r a b }
  have h : core H ≤ (core H).comap f := by
    unfold core at *
    apply sSup_le
    intro N hN b hb
    exact greatest H N hN.1 hN.2 (hN.2 a b hb)
  exact fun _ hb => h hb

lemma proper (ht : H ≠ ⊤) : core H ≠ ⊤ := by
  intro eq
  apply ht
  apply top_unique
  intro b _
  exact inside H (show b ∈ core H by rw [eq]; trivial)

lemma backward (e : LieEquiv R L L) (he : ∀ b, e b ∈ H → b ∈ H) :
    ∀ b, e b ∈ core H → b ∈ core H := by
  let f : L →ₗ[R] L :=
    { toFun := e
      map_add' := map_add e
      map_smul' := fun r b => map_smul e r b }
  have h : (core H).comap f ≤ core H := by
    apply greatest H
    · intro b hb
      exact he b (inside H hb)
    · intro a b hb
      change e ⁅a, b⁆ ∈ core H
      rw [e.map_lie]
      exact ideal_core H (e a) (e b) hb
  exact fun _ hb => h hb

theorem stable (e : LieEquiv R L L) (he : e '' (H : Set L) = (H : Set L)) :
    e '' (core H : Set L) = (core H : Set L) := by
  have forward (b : L) (hb : b ∈ H) : e b ∈ H := by
    change e b ∈ (H : Set L)
    rw [← he]
    exact ⟨b, hb, rfl⟩
  have reverse (b : L) (hb : e b ∈ H) : b ∈ H := by
    obtain ⟨a, ha, eq⟩ := (show e b ∈ e '' (H : Set L) by rw [he]; exact hb)
    have ab : a = b := e.injective eq
    subst a
    exact ha
  apply Set.Subset.antisymm
  · rintro _ ⟨b, hb, rfl⟩
    have inv (a : L) (ha : e.symm a ∈ H) : a ∈ H := by
      simpa using forward _ ha
    exact backward H e.symm inv (e b) (by simpa using hb)
  · intro b hb
    refine ⟨e.symm b, backward H e reverse _ ?_, e.apply_symm_apply b⟩
    simpa using hb

theorem largest (ht : H ≠ ⊤) :
    IsIdeal (core H) ∧ core H ≤ H.toSubmodule ∧ core H ≠ ⊤ ∧
    (∀ N : Submodule R L, N ≤ H.toSubmodule → IsIdeal N → N ≤ core H) ∧
    ∀ e : LieEquiv R L L, e '' (H : Set L) = (H : Set L) →
      e '' (core H : Set L) = (core H : Set L) :=
  ⟨ideal_core H, inside H, proper H ht, greatest H, stable H⟩

end Q473.Largest2650
