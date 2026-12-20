import SearchEffective23Min
import Q473Plus.Effect.PatchIndexCode

namespace SearchEffective23Min
open Q473Plus.Effect.Payload

variable {l : ℕ → ℕ} (sizes : ∀ x, Fin (l x) → ℕ)

def patchTest (x t : ℕ) : Bool :=
  (Encodable.decode (α := Σ i, Fin (sizes x i)) t).isSome

theorem patchSearch (dec : Computable₂ (patchTest sizes)) :
    Partrec (first (patchTest sizes)) :=
  recursive dec

theorem patchDom (x : ℕ) :
    (first (patchTest sizes) x).Dom ↔ Nonempty (Σ i, Fin (sizes x i)) := by
  rw [terminates]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨(Encodable.decode (α := Σ i, Fin (sizes x i)) t).get ht⟩
  · rintro ⟨p⟩
    exact ⟨Encodable.encode p, by simp [patchTest]⟩

theorem patchResult (x t : ℕ) (h : Nonempty (Σ i, Fin (sizes x i)))
    (ht : t ∈ first (patchTest sizes) x) :
    Encodable.decode t = some (firstPatchCode (sizes x) h) := by
  have hit := (terminates (patchTest sizes) x).mp ((patchDom sizes x).mpr h)
  obtain ⟨ok, early⟩ := (specification _ _ _).mp ht
  have e : t = Nat.find hit := by
    apply Nat.le_antisymm _ (Nat.find_min' hit ok)
    by_contra! lt
    have bad := early _ lt
    rw [Nat.find_spec hit] at bad
    cases bad
  subst t
  exact (Option.some_get (Nat.find_spec hit)).symm

end SearchEffective23Min
