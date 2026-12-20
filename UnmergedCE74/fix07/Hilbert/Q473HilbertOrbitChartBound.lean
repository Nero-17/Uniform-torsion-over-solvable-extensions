import Q473HilbertActualParameterCount

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas

theorem hilbert_orbit_chart_bound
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
    (locus : ∀ i, Set (markedPoints (U.f i ≫ p) F))
    (fin : ∀ i, (locus i).Finite)
    (bound : U.I₀ → ℕ) (size : ∀ i, (fin i).toFinset.card ≤ bound i)
    (localBound : ∀ i (x : markedPoints (U.f i ≫ p) F) a,
      Joint.relation P.2.2.2 D.c (z a).val (A.encode (chartImage U p ⟨i,x⟩)) →
      x ∈ locus i) :
    Finite I ∧ Nat.card I ≤ ∑ i, bound i := by
  classical
  have h := hilbert_actual_parameter_count C z distinct one solve correct P ok p A reads
    (fun i => (fin i).toFinset) (fun i x a ha =>
      (fin i).mem_toFinset.mpr (localBound i x a ha))
  exact ⟨h.1, h.2.trans (Finset.sum_le_sum fun i _ => size i)⟩

#print axioms hilbert_orbit_chart_bound
end Q473Plus.Effect.Payload
