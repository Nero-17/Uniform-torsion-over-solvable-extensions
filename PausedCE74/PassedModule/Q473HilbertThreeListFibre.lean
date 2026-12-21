import Q473HilbertListFirst
import Q473HilbertThreeFrameSamples

namespace Q473Plus.Effect.Payload
open Atlas.Query

variable {H L A : Type} [AddCommGroup H] [Field L] [DecidableEq L] [Encodable A] {m : ℕ}

def threeListFibreCheck473
    (first second : torsionPoints 3 H ≃+ (Fin (m+m) → ZMod 3))
    (ζ : L) (w : torsionPoints 3 H →+ torsionPoints 3 H →+ ZMod 3)
    (marks : Fin (m+m) → torsionPoints 3 H)
    (decode : A → Fin (m+m) → Fin (m+m) → ZMod 3) (xs : List A) : Bool :=
  !xs.isEmpty && xs.all fun a =>
    threeFrameChangeCheck473 first second (fun i => first (marks i)) (decode a)
      (fun i j => (ζ ^ (w (marks i) (marks j)).val)^2) ζ

theorem threeListFibreFirst473
    (first second : torsionPoints 3 H ≃+ (Fin (m+m) → ZMod 3))
    (ζ : L) (primitive : IsPrimitiveRoot ζ 3)
    (w : torsionPoints 3 H →+ torsionPoints 3 H →+ ZMod 3)
    (marks : Fin (m+m) → torsionPoints 3 H)
    (decode : A → Fin (m+m) → Fin (m+m) → ZMod 3) (xs : List A)
    (hit : threeListFibreCheck473 first second ζ w marks decode xs = true) :
    ∃ i ≤ Encodable.encode xs, ∃ ys : List A,
      (Encodable.decode i : Option (List A)) = some ys ∧ ys ≠ [] ∧
      (∀ j < i, hilbertListTest473 (threeListFibreCheck473 first second ζ w marks decode) j = false) ∧
      ∀ t : Fin ys.length,
        (∀ k, second.symm (decode (ys.get t) k) = marks k) ∧
        ∃ e : (Fin (m+m) → ZMod 3) ≃+ torsionPoints 3 H,
          (∀ k, e (Pi.single k 1) = marks k) ∧
          ∀ x z, w (e x) (e z) =
            ∑ k, x k * (∑ j, z j * symplecticEntry 3 k j) := by
  obtain ⟨_, i, bound, ⟨ys, dec, ok⟩, prev⟩ := hilbertListFirst473
    (threeListFibreCheck473 first second ζ w marks decode) xs hit
  unfold threeListFibreCheck473 at ok
  obtain ⟨ne, all⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨i, bound, ys, dec, ?_, prev, ?_⟩
  · intro h
    subst ys
    simp at ne
  intro t
  have test := List.all_eq_true.mp all (ys.get t) (List.get_mem ys t)
  obtain ⟨same, _, e, basis, form⟩ := threeFrameChangeRead473 first second
    (fun k => first (marks k)) (decode (ys.get t))
    (fun k j => (ζ ^ (w (marks k) (marks j)).val)^2) ζ primitive w
    (by intro k j; simp only [AddEquiv.symm_apply_apply]) test
  refine ⟨?_, e, ?_, form⟩
  · intro k
    exact (same k).symm.trans (first.symm_apply_apply (marks k))
  · intro k
    exact first.injective (basis k).1

#print axioms threeListFibreFirst473
end Q473Plus.Effect.Payload
