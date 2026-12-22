import Q473Plus.Effect.ScaledFrames
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K S J : Type} [Field K] [Field S] [Algebra K S]
  (A : J → Subalgebra K S) (h t : J → Sˣ)
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]

theorem scaled_tuple (p : X) (hp : ∀ i, p ∈ tupleOpen A j i)
    (e : X.presheaf.stalk p ≃+* S) (d : ℤ × ℤ) (cover : iSup (tupleOpen A j) = ⊤)
    (M : X.Modules) (f : ∀ i, SheafOfModules.over M (tupleOpen A j i) ≅ SheafOfModules.unit _)
    (norm : ∀ i k, e.symm (chartFactor h t d i) • M.presheaf.germ _ p (hp i)
        (frameOfIso M (tupleOpen A j i) (f i)) =
      e.symm (chartFactor h t d k) • M.presheaf.germ _ p (hp k)
        (frameOfIso M (tupleOpen A j k) (f k))) :
    isLineModule M ∧ ∃ B : TupleFrames A h t j p hp e d, B.M = M := by
  constructor
  · intro x
    have hx : x ∈ iSup (tupleOpen A j) := by rw [cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨_,hi,⟨f i⟩⟩
  choose a ratio frame using scaled_transition M _ f p hp e _ norm
  refine ⟨⟨M,fun i => frameOfIso M _ (f i),a,ratio,frame,
    fun i => iso_local_frame M _ (f i),?_,?_⟩,rfl⟩
  · intro F _ x
    obtain ⟨i,g⟩ := point_chart _ cover x
    exact frame_rank M _ (f i) x g
  · intro F _ x i g
    exact frame_nonzero M _ (f i) x g
end
end Q473Plus.Effect.Payload
