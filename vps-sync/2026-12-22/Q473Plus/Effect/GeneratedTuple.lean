import Q473Plus.Effect.FrameSpan
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {J : Type} {n : ℕ}
  (M : X.Modules) (U : J → X.Opens) (u : ∀ j, Γ(M,U j))
  (r : ∀ j, Fin n → Γ(X,U j))

theorem assemble_generated {R : Type} [CommRing R] (j : Spec (CommRingCat.of R) ⟶ X)
    (z : Fin n → R) (a : J) (hj : ⊤ ≤ j ⁻¹ᵁ U a)
    (coords : ∀ k, chartScalar j hj (r a k) = z k)
    (cover : iSup U = ⊤)
    (compat : ∀ k i l,
      M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U l ≤ U i)).op (r i k • u i) =
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U l ≤ U l)).op (r l k • u l))
    (unit : ∀ i, ∃ k, IsUnit (r i k))
    (localFrame : ∀ i (V : X.Opens) (g : V ≤ U i) (s : Γ(M,V)),
      ∃ a : Γ(X,V), a • M.presheaf.map (homOfLE g).op (u i) = s)
    (rank : ∀ (F : Type) [Field F] (x : Spec (CommRingCat.of F) ⟶ X),
      Module.finrank F (atPoint M x) = 1)
    (basis : ∀ (F : Type) [Field F] (x : Spec (CommRingCat.of F) ⟶ X)
      (i : J) (h : ⊤ ≤ x ⁻¹ᵁ U i), fibreValue M x (u i) h ≠ 0) :
    ∃ P : ChartSystem j z, P.M = M ∧ ∀ x : X, ∃ k, spansAt P.M (P.s k) x trivial := by
  obtain ⟨s, res⟩ := glue_sections M U u r cover compat
  refine ⟨⟨M,s,⟨U a,hj,u a,r a,res a,coords⟩,rank,?_⟩,rfl,?_⟩
  · intro F _ x
    obtain ⟨i,h⟩ := point_chart U cover x
    exact local_nonzero M U u r x s i h (basis F x i h) (unit i) (res i)
  · intro x
    have hx : x ∈ iSup U := by rw [cover]; trivial
    obtain ⟨i,hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨k,hk⟩ := unit i
    exact ⟨k,unit_spans M (s k) (u i) (r i k) hk (res i k) x hi
      (frame_spans M (u i) (localFrame i) x hi)⟩

end
end Q473Plus.Effect.Payload
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K S J : Type} [Field K] [Field S] [Algebra K S]
  (A : J → Subalgebra K S) (h t : J → Sˣ)
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]

theorem generated_tuple {n : ℕ} (d : ℤ × ℤ) (s : Fin n → S × (∀ i, A i))
    (hs : ∀ k, s k ∈ tupleSpace A h t d) (unit : ∀ i, ∃ k, IsUnit ((s k).2 i))
    (cover : iSup (tupleOpen A j) = ⊤)
    (p : X) (hp : ∀ i, p ∈ tupleOpen A j i) (e : X.presheaf.stalk p ≃+* S)
    (realize : ∀ i (a : A i), e (X.presheaf.germ _ p (hp i) (chartLift (j i) a)) = (a : S))
    (M : X.Modules) (u : ∀ i, Γ(M,tupleOpen A j i))
    (transition : ∀ i l, Γ(X,tupleOpen A j i ⊓ tupleOpen A j l))
    (ratio : ∀ i l, e (X.presheaf.germ (tupleOpen A j i ⊓ tupleOpen A j l) p
      ⟨hp i,hp l⟩ (transition i l)) * chartFactor h t d i = chartFactor h t d l)
    (frame : ∀ i l, M.presheaf.map (homOfLE
      (inf_le_left : tupleOpen A j i ⊓ tupleOpen A j l ≤ tupleOpen A j i)).op (u i) =
      transition i l • M.presheaf.map (homOfLE
      (inf_le_right : tupleOpen A j i ⊓ tupleOpen A j l ≤ tupleOpen A j l)).op (u l))
    (localFrame : ∀ i (V : X.Opens) (g : V ≤ tupleOpen A j i) (s : Γ(M,V)),
      ∃ a : Γ(X,V), a • M.presheaf.map (homOfLE g).op (u i) = s)
    (rank : ∀ (F : Type) [Field F] (x : Spec (CommRingCat.of F) ⟶ X),
      Module.finrank F (atPoint M x) = 1)
    (basis : ∀ (F : Type) [Field F] (x : Spec (CommRingCat.of F) ⟶ X)
      (i : J) (h : ⊤ ≤ x ⁻¹ᵁ tupleOpen A j i), fibreValue M x (u i) h ≠ 0) (a : J) :
    ∃ P : ChartSystem (j a) (fun k => (s k).2 a), P.M = M ∧ ∀ x : X, ∃ k, spansAt P.M (P.s k) x trivial := by
  let r := fun i k => chartLift (j i) ((s k).2 i)
  refine assemble_generated M (tupleOpen A j) u r (j a) _ a
    ((j a).preimage_image_eq ⊤).ge (fun k => chartLift_value _ _) cover ?_ ?_ localFrame rank basis
  · refine germ_overlap M _ u r p hp e (chartFactor h t d) (fun k => (s k).1)
      transition ratio frame ?_
    intro i k
    exact (realize i _).trans (section_value_generic A h t d _ (hs k) i)
  · intro i
    obtain ⟨k,hk⟩ := unit i
    exact ⟨k,chartLift_unit _ _ hk⟩
end
end Q473Plus.Effect.Payload
