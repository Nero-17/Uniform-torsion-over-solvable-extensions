import Q473Plus.Effect.IsoTransition
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {K S J : Type} [Field K] [Field S] [Algebra K S]
  (A : J → Subalgebra K S) (h t : J → Sˣ)
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]

def isLineModule (M : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (SheafOfModules.over M U ≅ SheafOfModules.unit _)

theorem normalized_frames (p : X) (hp : ∀ i, p ∈ tupleOpen A j i)
    (e : X.presheaf.stalk p ≃+* S) (d : ℤ × ℤ) (cover : iSup (tupleOpen A j) = ⊤)
    (M : X.Modules) (f : ∀ i, SheafOfModules.over M (tupleOpen A j i) ≅ SheafOfModules.unit _)
    (v : stalkSpace M p ≃ₗ[X.presheaf.stalk p] X.presheaf.stalk p)
    (norm : ∀ i, e (v (M.presheaf.germ _ p (hp i)
      (frameOfIso M (tupleOpen A j i) (f i)))) * chartFactor h t d i = 1)
    (rank : ∀ (F : Type) [Field F] (x : Spec (CommRingCat.of F) ⟶ X),
      Module.finrank F (atPoint M x) = 1)
    (basis : ∀ (F : Type) [Field F] (x : Spec (CommRingCat.of F) ⟶ X)
      (i : J) (g : ⊤ ≤ x ⁻¹ᵁ tupleOpen A j i),
      fibreValue M x (frameOfIso M (tupleOpen A j i) (f i)) g ≠ 0) :
    isLineModule M ∧ ∃ B : TupleFrames A h t j p hp e d, B.M = M := by
  constructor
  · intro x
    have hx : x ∈ iSup (tupleOpen A j) := by rw [cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨_,hi,⟨f i⟩⟩
  choose a ratio frame using iso_transition M _ f p hp e v _ norm
  exact ⟨⟨M,fun i => frameOfIso M _ (f i),a,ratio,frame,
    fun i => iso_local_frame M _ (f i),rank,basis⟩,rfl⟩
end
end Q473Plus.Effect.Payload
