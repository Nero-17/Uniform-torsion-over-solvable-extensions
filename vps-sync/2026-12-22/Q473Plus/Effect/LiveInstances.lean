import Q473Plus.Effect.LiveIndices
import Q473Plus.Effect.PatchIndexCode
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory Atlas
variable {I : Type} {l : ℕ} (d : Fin l ≃ I) (r : I → ℕ)

@[instance_reducible] def numberedFintype : Fintype I := Fintype.ofEquiv (Fin l) d
@[instance_reducible] def numberedEncodable : Encodable I := Encodable.ofEquiv (Fin l) d.symm
def numberedDecidableEq : DecidableEq I := fun i j =>
  decidable_of_iff (d.symm i = d.symm j) d.symm.injective.eq_iff

@[instance_reducible] def numberedPatchFintype : Fintype (Σ i, Fin (r i)) :=
  Fintype.ofEquiv _ (patchEquiv d r)
def numberedPatchDecidableEq : DecidableEq (Σ i, Fin (r i)) :=
  numberedDecidableEqAux (patchEquiv d r)
where
  numberedDecidableEqAux {A B : Type} [DecidableEq A] (e : A ≃ B) : DecidableEq B :=
    fun i j => decidable_of_iff (e.symm i = e.symm j) e.symm.injective.eq_iff

theorem numbered_encode (i : I) :
    @Encodable.encode _ (numberedEncodable d) i = Encodable.encode (d.symm i) := rfl

theorem numbered_patch_encode (j : Σ i, Fin (r i)) :
    @Encodable.encode _ (patchEncodable d r) j =
      Encodable.encode ((patchEquiv d r).symm j) := rfl

theorem numbered_patch_decode (k : ℕ) :
    @Encodable.decode _ (patchEncodable d r) k =
      Option.map (patchEquiv d r) (Encodable.decode k) := by
  unfold patchEncodable Encodable.ofEquiv Encodable.ofLeftInverse Encodable.ofLeftInjection
  change ((Encodable.decode (α := Σ q, Fin (r (d q))) k).bind (some ∘ (patchEquiv d r))) = _
  cases Encodable.decode (α := Σ q, Fin (r (d q))) k <;> rfl

variable {K : Type} [Field K] [DecidableEq K] [Encodable K] {n : ℕ}
  {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of K)) (g : X ⟶ projective I)
  (e : Fin n ≃ I) (P : Fin n → List (Formula K (Fin n))) (all : allPatchRelations π g e P)

def firstLiveIndex (h : Nonempty (live g)) : live g :=
  liveNumbering π g e P all ⟨0,by
    obtain ⟨i⟩ := h
    exact Nat.zero_lt_of_lt ((liveNumbering π g e P all).symm i).isLt⟩

theorem firstLiveIndex_value (h : Nonempty (live g)) :
    e.symm (firstLiveIndex π g e P all h).val =
      ((liveIndices P).orderIsoOfFin rfl ⟨0,by
        obtain ⟨i⟩ := h
        exact Nat.zero_lt_of_lt ((liveNumbering π g e P all).symm i).isLt⟩).val :=
  liveNumbering_value π g e P all _
end Q473Plus.Effect.Payload
