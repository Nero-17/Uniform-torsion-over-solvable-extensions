import Q473HilbertThreeProjectiveRead

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry Atlas Atlas.Query
open UniformBombieriLang.BirationalTypes
open Q473Plus.Effect.FiniteProof GeometricFamily GeometricFamily.Ranked Degree
open GeometricFamily.Ranked.ChildTags

private theorem firstThreeFrameHit473 {α : Type} (test : α → Bool)
    (xs : List α) (s : α) (hit : xs.find? test = some s) :
    ∃ pre post : List α, xs = pre ++ s :: post ∧
      (∀ a ∈ pre, test a = false) ∧ test s = true := by
  induction xs with
  | nil => simp at hit
  | cons a xs ih =>
    cases ha : test a with
    | true =>
      have eq : a = s := by simpa [List.find?, ha] using hit
      subst s
      exact ⟨[], xs, rfl, by simp, ha⟩
    | false =>
      have rest : xs.find? test = some s := by simpa [List.find?, ha] using hit
      obtain ⟨pre, post, eq, fail, ok⟩ := ih rest
      refine ⟨a :: pre, post, by simp [eq], ?_, ok⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact ha
      · exact fail b h

theorem HilbertMarkedGeometry.threeFirstProjectiveRead473
    {K L : Type} [Field K] [Field L] [IsAlgClosed L] [Algebra K L] [DecidableEq L]
    {X Y E : Scheme.{0}} {q : Y ⟶ Spec (.of K)} (H : FineHilbertRepresentation q)
    (u : E ⟶ Y) (U : X.OpenCover.{0}) (p : X ⟶ Spec (.of K))
    (families : ∀ i, H.Family (U.f i ≫ p))
    {n m : ℕ} (r : ℕ) (valid : Query K (Fin n)) (orbit : Query K (Fin n ⊕ Fin n))
    (D : PresentationCode K n)
    (w : HilbertMarkedGeometry (L := L) H u U p families r valid orbit D)
    (y : markedPoints q L) (labels : Fin (m+m) ≃ w.M) :
    letI := w.ag
    ∀ (first second : torsionPoints 3 (w.A y) ≃+ (Fin (m+m) → ZMod 3))
      (ζ : L), IsPrimitiveRoot ζ 3 →
    ∀ (samples : List (ThreeFrameSample473 m L))
      (pair : torsionPoints 3 (w.A y) →+ torsionPoints 3 (w.A y) →+ ZMod 3),
    ∀ s : ThreeFrameSample473 m L,
    samples.find? (fun a => threeFrameChangeCheck473 first second a.left a.right a.commutator ζ) = some s →
    (∀ i j, s.commutator i j =
      (ζ ^ (pair (first.symm (s.left i)) (first.symm (s.left j))).val)^2) →
    (∀ i, ∃ a b : L, a ≠ 0 ∧
      a • w.coords y (second.symm (s.right i)).val = b • w.coords y (w.mark y (labels i))) →
    ∃ pre post : List (ThreeFrameSample473 m L), samples = pre ++ s :: post ∧
      (∀ a ∈ pre, threeFrameChangeCheck473 first second a.left a.right a.commutator ζ = false) ∧
      ∃ e : (Fin (m+m) → ZMod 3) ≃+ torsionPoints 3 (w.A y),
        (∀ k, (e (Pi.single (labels.symm k) 1)).val = w.mark y k) ∧
        ∀ x z, pair (e x) (e z) =
          ∑ i, x i * (∑ j, z j * symplecticEntry 3 i j) := by
  letI := w.ag
  intro first second ζ primitive samples pair s hit lifts projective
  obtain ⟨pre, post, eq, fail, ok⟩ := firstThreeFrameHit473
    (fun a : ThreeFrameSample473 m L =>
      threeFrameChangeCheck473 first second a.left a.right a.commutator ζ) samples s hit
  refine ⟨pre, post, eq, fail, ?_⟩
  have checked : threeFrameSamplesCheck473 first second ζ [s] = true := by
    simp [threeFrameSamplesCheck473, ok]
  refine HilbertMarkedGeometry.threeProjectiveRead473 H u U p families r valid orbit D w y
    labels first second ζ primitive [s] pair ?_ checked ⟨0, by simp⟩ projective
  intro t
  have ht : t = ⟨0, by simp⟩ := by
    apply Fin.ext
    change t.val = 0
    have h : t.val < 1 := t.isLt
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
  subst t
  exact lifts

#print axioms HilbertMarkedGeometry.threeFirstProjectiveRead473
end Q473Plus.Effect.Payload


