import Q473HilbertCheckedCandidates

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

theorem hilbert_actual_parameter_count
    {X E : Scheme.{0}} {u : E ⟶ X} {U : X.OpenCover.{0}} [Fintype U.I₀]
    {F R : Type} [Field F] {n r : ℕ} {orbit : Query R (Fin n ⊕ Fin n)}
    {D : HilbertReal24Frames u U F R n r orbit} {valid : Query R (Fin n)}
    (C : HilbertReal24ClassOrbit D (fun i => U.f i) valid)
    {I : Type} (z : I → {z : Fin n → F // Query.holds D.c valid z})
    (distinct : ∀ a b, Query.holds D.c orbit (Sum.elim (z a).val (z b).val) → a = b)
    (one : R) (solve : Query R Empty → Bool)
    (correct : ∀ a, solve a = true ↔ Query.holds D.c a (Empty.elim : Empty → F))
    (P : PresentationCode R n) (ok : Query.checkOrbit solve one valid orbit P = true)
    (p : X ⟶ Spec (.of F))
    (A : HilbertChartInterpretation U p p (fun i => U.f i) D.c valid orbit P F)
    (reads : ∀ b : hilbertChartPoints U p F, A.data b = D.read b.1 b.2.val)
    (charts : ∀ i, Finset (markedPoints (U.f i ≫ p) F))
    (localBound : ∀ i (x : markedPoints (U.f i ≫ p) F) a,
      Joint.relation P.2.2.2 D.c (z a).val (A.encode (chartImage U p ⟨i,x⟩)) →
      x ∈ charts i) :
    Finite I ∧ Nat.card I ≤ ∑ i, (charts i).card := by
  classical
  let coord := fun (i : U.I₀) (t : ↥(charts i)) => A.encode (chartImage U p ⟨i,t.val⟩)
  have rel : ∀ i (t : ↥(charts i)),
      Joint.relation P.2.2.2 D.c (D.read i t.val.val) (coord i t) := by
    intro i t
    have h := A.rel ⟨i,t.val⟩
    rw [reads] at h
    exact h
  have target : ∀ (a : I) (y : Fin P.1 → F), P.2.2.1.holds D.c y →
      Joint.relation P.2.2.2 D.c (z a).val y → ∃ i t, coord i t = y := by
    intro a y hy h
    obtain ⟨x, hx⟩ := A.image y hy
    obtain ⟨i,v,hv⟩ := hilbert_lift_field_point U x.val
    have base : v ≫ U.f i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap F F)) := by
      rw [← Category.assoc, hv, x.property]
    let b : markedPoints (U.f i ≫ p) F := ⟨v,base⟩
    have eq : chartImage U p ⟨i,b⟩ = x := Subtype.ext hv
    have he := (congrArg A.encode eq).trans hx
    have mem := localBound i b a (by rw [he]; exact h)
    exact ⟨i, ⟨b,mem⟩, he⟩
  have result := hilbert_checked_candidates C z distinct (fun i => ↥(charts i))
    (fun _ t => t.val.val) one solve correct P ok coord rel target
  simpa only [Fintype.card_coe] using result.2

#print axioms hilbert_actual_parameter_count
end Q473Plus.Effect.Payload

