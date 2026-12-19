import Q473Plus.Effect.TupleSystem
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {J : Type} {n : ℕ}
  (M : X.Modules) (U : J → X.Opens) (u : ∀ j, Γ(M,U j))
  (r : ∀ j, Fin n → Γ(X,U j))

theorem assemble_fixed {R : Type} [CommRing R] (j : Spec (CommRingCat.of R) ⟶ X)
    (z : Fin n → R) (a : J) (hj : ⊤ ≤ j ⁻¹ᵁ U a)
    (coords : ∀ k, chartScalar j hj (r a k) = z k)
    (cover : iSup U = ⊤)
    (compat : ∀ k i l,
      M.presheaf.map (homOfLE (inf_le_left : U i ⊓ U l ≤ U i)).op (r i k • u i) =
      M.presheaf.map (homOfLE (inf_le_right : U i ⊓ U l ≤ U l)).op (r l k • u l))
    (unit : ∀ i, ∃ k, IsUnit (r i k))
    (rank : ∀ (F : Type) [Field F] (x : Spec (CommRingCat.of F) ⟶ X),
      Module.finrank F (atPoint M x) = 1)
    (basis : ∀ (F : Type) [Field F] (x : Spec (CommRingCat.of F) ⟶ X)
      (i : J) (h : ⊤ ≤ x ⁻¹ᵁ U i), fibreValue M x (u i) h ≠ 0) :
    ∃ P : ChartSystem j z, P.M = M := by
  obtain ⟨s, res⟩ := glue_sections M U u r cover compat
  refine ⟨⟨M,s,⟨U a,hj,u a,r a,res a,coords⟩,rank,?_⟩,rfl⟩
  intro F _ x
  obtain ⟨i,h⟩ := point_chart U cover x
  exact local_nonzero M U u r x s i h (basis F x i h) (unit i) (res i)
end
end Q473Plus.Effect.Payload
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K S J : Type} [Field K] [Field S] [Algebra K S]
  (A : J → Subalgebra K S) (h t : J → Sˣ)
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]

theorem fixed_tuple {n : ℕ} (d : ℤ × ℤ) (s : Fin n → S × (∀ i, A i))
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
    (rank : ∀ (F : Type) [Field F] (x : Spec (CommRingCat.of F) ⟶ X),
      Module.finrank F (atPoint M x) = 1)
    (basis : ∀ (F : Type) [Field F] (x : Spec (CommRingCat.of F) ⟶ X)
      (i : J) (h : ⊤ ≤ x ⁻¹ᵁ tupleOpen A j i), fibreValue M x (u i) h ≠ 0) (a : J) :
    ∃ P : ChartSystem (j a) (fun k => (s k).2 a), P.M = M := by
  let r := fun i k => chartLift (j i) ((s k).2 i)
  refine assemble_fixed M (tupleOpen A j) u r (j a) _ a
    ((j a).preimage_image_eq ⊤).ge (fun k => chartLift_value _ _) cover ?_ ?_ rank basis
  · refine germ_overlap M _ u r p hp e (chartFactor h t d) (fun k => (s k).1)
      transition ratio frame ?_
    intro i k
    exact (realize i _).trans (section_value_generic A h t d _ (hs k) i)
  · intro i
    obtain ⟨k,hk⟩ := unit i
    exact ⟨k,chartLift_unit _ _ hk⟩
end
end Q473Plus.Effect.Payload
