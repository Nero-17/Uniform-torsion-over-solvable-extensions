import Q473Plus.Effect.ProductFrames
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K S J : Type} [Field K] [Field S] [Algebra K S]
  (A : J → Subalgebra K S) (h t : J → Sˣ)
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]

theorem scaled_with_basis (p : X) (hp : ∀ i, p ∈ tupleOpen A j i)
    (e : X.presheaf.stalk p ≃+* S) (d : ℤ × ℤ) (cover : iSup (tupleOpen A j) = ⊤)
    (M : X.Modules) (f : ∀ i, SheafOfModules.over M (tupleOpen A j i) ≅ SheafOfModules.unit _)
    (norm : ∀ i k, e.symm (chartFactor h t d i) • M.presheaf.germ _ p (hp i)
        (frameOfIso M (tupleOpen A j i) (f i)) =
      e.symm (chartFactor h t d k) • M.presheaf.germ _ p (hp k)
        (frameOfIso M (tupleOpen A j k) (f k))) :
    isLineModule M ∧ ∃ B : TupleFrames A h t j p hp e d, B.M = M ∧
      ∃ g : ∀ i, SheafOfModules.over B.M (tupleOpen A j i) ≅ SheafOfModules.unit _,
        ∀ i, B.u i = frameOfIso B.M _ (g i) := by
  constructor
  · intro x
    have hx : x ∈ iSup (tupleOpen A j) := by rw [cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨_,hi,⟨f i⟩⟩
  choose a ratio frame using scaled_transition M _ f p hp e _ norm
  refine ⟨⟨M,fun i => frameOfIso M _ (f i),a,ratio,frame,
    fun i => iso_local_frame M _ (f i),?_,?_⟩,rfl,f,fun _ => rfl⟩
  · intro F _ x
    obtain ⟨i,g⟩ := point_chart _ cover x
    exact frame_rank M _ (f i) x g
  · intro F _ x i g
    exact frame_nonzero M _ (f i) x g

theorem tensor_presentation [IsIntegral X] [Fintype J] [Encodable J] {l b : ℕ}
    (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
    (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (ht : ∀ i, T i ∈ tupleSpace A h t (b,-1))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (units : ∀ j, IsUnit ((T j).2 j)) (c : ℕ)
    (cover : iSup (tupleOpen A j) = ⊤)
    (p : X) (hp : ∀ i, p ∈ tupleOpen A j i) (e : X.presheaf.stalk p ≃+* S)
    (realize : ∀ i (a : A i), e (X.presheaf.germ _ p (hp i) (chartLift (j i) a)) = (a : S))
    (D : TupleFrames A h t j p hp e (0,1))
    (Q : TupleFrames A h t j p hp e (((b+c : ℕ) : ℤ),-1))
    (f : ∀ i, SheafOfModules.over D.M (tupleOpen A j i) ≅ SheafOfModules.unit _)
    (g : ∀ i, SheafOfModules.over Q.M (tupleOpen A j i) ≅ SheafOfModules.unit _)
    (hf : ∀ i, D.u i = frameOfIso D.M _ (f i))
    (hg : ∀ i, Q.u i = frameOfIso Q.M _ (g i)) (i : J) :
    ∃ (B : ChartSystem (j i) (posCoords A H i b c))
      (C : ChartSystem (j i) (negCoords A H T i c)),
      Nonempty (tensorLine D.M C.M ≅ B.M) ∧ isLineModule B.M ∧ isLineModule C.M ∧
      (∀ x : X, ∃ k, spansAt B.M (B.s k) x trivial) ∧
      (∀ x : X, ∃ k, spansAt C.M (C.s k) x trivial) := by
  have aux (d : ℤ × ℤ) (hd : d = (((b+c : ℕ) : ℤ),0))
      (R : TupleFrames A h t j p hp e d) (hr : R.M = tensorLine D.M Q.M) :
      ∃ P : TupleFrames A h t j p hp e (((b+c : ℕ) : ℤ),0), P.M = tensorLine D.M Q.M := by
    subst d
    exact ⟨R,hr⟩
  obtain ⟨P,hP⟩ := aux _ (by simp [Prod.mk_add_mk])
    (product_frames A h t j D Q f g hf hg cover) rfl
  obtain ⟨B,C,hB,hC,gB,gC⟩ := paired_systems A h t j H T hh ht pivot units c
    cover p hp e realize P Q i
  refine ⟨B,C,⟨eqToIso (by rw [hB,hC,hP])⟩,?_,?_,gB,gC⟩
  · rw [hB,hP]
    intro x
    have hx : x ∈ iSup (tupleOpen A j) := by rw [cover]; trivial
    obtain ⟨k,hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨_,hk,⟨tensorTriv D.M Q.M _ (f k) (g k)⟩⟩
  · rw [hC]
    intro x
    have hx : x ∈ iSup (tupleOpen A j) := by rw [cover]; trivial
    obtain ⟨k,hk⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨_,hk,⟨g k⟩⟩
end
end Q473Plus.Effect.Payload
