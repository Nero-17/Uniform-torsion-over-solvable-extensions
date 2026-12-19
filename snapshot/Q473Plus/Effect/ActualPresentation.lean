import Q473Plus.Effect.FramesFromTuples
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K S J : Type} [Field K] [Field S] [Algebra K S]
  (A : J → Subalgebra K S) (h t : J → Sˣ)
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]

theorem actual_presentation [IsIntegral X] [Fintype J] [Encodable J] {l b : ℕ}
    (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
    (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (ht : ∀ i, T i ∈ tupleSpace A h t (b,-1))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (units : ∀ j, IsUnit ((T j).2 j)) (c : ℕ)
    (cover : iSup (tupleOpen A j) = ⊤)
    (p : X) (hp : ∀ i, p ∈ tupleOpen A j i) (e : X.presheaf.stalk p ≃+* S)
    (realize : ∀ i (a : A i), e (X.presheaf.germ _ p (hp i) (chartLift (j i) a)) = (a : S))
    (D : X.Modules) (f : ∀ i, SheafOfModules.over D (tupleOpen A j i) ≅ SheafOfModules.unit _)
    (norm : ∀ i k, e.symm (chartFactor h t (0,1) i) • D.presheaf.germ _ p (hp i)
        (frameOfIso D (tupleOpen A j i) (f i)) =
      e.symm (chartFactor h t (0,1) k) • D.presheaf.germ _ p (hp k)
        (frameOfIso D (tupleOpen A j k) (f k))) (i : J) :
    ∃ (B : ChartSystem (j i) (posCoords A H i b c))
      (C : ChartSystem (j i) (negCoords A H T i c)),
      Nonempty (tensorLine D C.M ≅ B.M) ∧ isLineModule B.M ∧ isLineModule C.M ∧
      (∀ x : X, ∃ k, spansAt B.M (B.s k) x trivial) ∧
      (∀ x : X, ∃ k, spansAt C.M (C.s k) x trivial) := by
  obtain ⟨_,R,hR,g,hg⟩ := scaled_with_basis A h t j p hp e (0,1) cover D f norm
  obtain ⟨Q,k,hk⟩ := frames_from_tuples A h t j _ (negativeSystem A H T c)
    (negative_mem A h t H T hh ht c)
    (fun i => (local_generators A h t H T hh pivot units (b+c) c i).2)
    cover p hp e realize
  rw [← hR]
  exact tensor_presentation A h t j H T hh ht pivot units c cover p hp e realize R Q g k hg hk i
end
end Q473Plus.Effect.Payload
