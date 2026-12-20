import SearchProject19Verify
namespace Q473Plus.Effect.FiniteProof
open Degree SearchProgramRoot Extend19 Payload.GeometricFamily

variable {K I α : Type} [Field K] [CharZero K] [Encodable I]
    {J : I → Type} [∀ i, Finite (J i)]
    (E : ∀ i, List (MvPolynomial (J i) K)) (D : ℕ) (occ : α → ℕ → Prop)

theorem project19WideSample {b : α} {fs : List α} {m : ℕ}
    (w : Project19Fibre occ b fs m) :
    sampleCheck (nativeRootOccurs E D occ) m (.project (.inr b) (fs.map Sum.inr)) := by
  rw [w.card]
  refine project19Sample _ _ _ w.s w.op w.bad w.graph w.act w.target w.exception
    w.receipt w.answer w.checked w.sound w.base ?_ ?_
  · intro xs hlen hs ho
    rw [List.length_map] at hlen
    have hi : ((fs.map (Sum.inr : α → ℕ ⊕ α))[xs.length]?).getD (.inr b) =
        Sum.inr (fs[xs.length]?.getD b) := by
      rw [List.getElem?_map]
      cases fs[xs.length]? <;> rfl
    rw [hi]
    exact w.step xs hlen hs ho
  · intro xs hlen hs ho
    rw [List.length_map] at hlen
    exact w.last xs hlen hs ho

theorem project19WideSafe [DecidableEq α]
    (read : α → ℕ → Option (α × List α))
    (realize : ∀ a t b fs, read a t = some (b,fs) → ∀ m, occ a m →
      Nonempty (Project19Fibre occ b fs m))
    (a : α) (u : Instruction (ℕ ⊕ α)) (t : ℕ)
    (h : project19Check read a u t = true) (m : ℕ) (hm : occ a m) :
    sampleCheck (nativeRootOccurs E D occ) m u := by
  cases hr : read a t with
  | none => simp [project19Check, hr] at h
  | some p =>
    obtain ⟨b, fs⟩ := p
    cases u <;> simp only [project19Check, hr, Bool.false_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨w⟩ := realize a t b fs hr m hm
    exact project19WideSample E D occ w

#print axioms project19WideSafe
end Q473Plus.Effect.FiniteProof
