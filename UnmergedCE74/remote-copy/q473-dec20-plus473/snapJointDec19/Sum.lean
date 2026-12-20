import SearchChartEnd

namespace Q473Plus.Effect.FiniteProof

def affineDegreeMaximum {D : ℕ} {ι : Type} [Fintype ι]
    (b : Fin D → ι → ℕ) : ℕ :=
  Finset.univ.sup fun e => ∑ i, b e i

theorem affineDegreeMaximum_leaves {D : ℕ} {ι X : Type} [Fintype ι]
    (b : Fin D → ι → ℕ) (e : Fin D) (U : ι → Finset X)
    (localBound : ∀ i, (U i).card ≤ b e i)
    (s : Finset X) (cover : ∀ x ∈ s, ∃ i, x ∈ U i) :
    s.card ≤ affineDegreeMaximum b := by
  classical
  have sub : s ⊆ Finset.univ.biUnion U := by
    intro x hx
    obtain ⟨i,hi⟩ := cover x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hi⟩
  calc
    s.card ≤ (Finset.univ.biUnion U).card := Finset.card_le_card sub
    _ ≤ ∑ i, (U i).card := Finset.card_biUnion_le
    _ ≤ ∑ i, b e i := Finset.sum_le_sum fun i _ => localBound i
    _ ≤ affineDegreeMaximum b :=
      Finset.le_sup (f := fun j => ∑ i, b j i) (Finset.mem_univ e)

open Payload Payload.GeometricFamily CategoryTheory AlgebraicGeometry

theorem affineDegreeMaximum_family {D : ℕ} {ι X K : Type} [Fintype ι] [Field K]
    (b : Fin D → ι → ℕ) (F : Fin D → ι → GeometricFamily K)
    (bounds : ∀ j i, Degree.familyBound (F j i) (b j i))
    (e : Fin D) (a : ∀ i, Spec (CommRingCat.of K) ⟶ (F e i).B)
    (ha : ∀ i, (F e i).valid (a i))
    (encode : X → Σ i, (F e i).points (a i)) (inj : Function.Injective encode) :
    Finite X ∧ Nat.card X ≤ affineDegreeMaximum b := by
  classical
  letI : ∀ i, Fintype ((F e i).points (a i)) := fun i => by
    letI := (bounds e i (a i) (ha i)).1
    exact Fintype.ofFinite _
  letI : Finite X := Finite.of_injective encode inj
  letI := Fintype.ofFinite X
  refine ⟨inferInstance, ?_⟩
  rw [Nat.card_eq_fintype_card]
  apply (Fintype.card_le_of_injective encode inj).trans
  rw [Fintype.card_sigma]
  apply le_trans _ (Finset.le_sup (f := fun j => ∑ i, b j i) (Finset.mem_univ e))
  apply Finset.sum_le_sum
  intro i _
  simpa only [Nat.card_eq_fintype_card] using (bounds e i (a i) (ha i)).2

end Q473Plus.Effect.FiniteProof
