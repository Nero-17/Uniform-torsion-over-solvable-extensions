import Q473Plus.Effect.GeneratedTuple
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} [IsIntegral X] {K S J : Type} [Field K] [Field S] [Algebra K S]
  (A : J → Subalgebra K S) (h t : J → Sˣ)
  (j : ∀ i, Spec (CommRingCat.of (A i)) ⟶ X) [∀ i, IsOpenImmersion (j i)]

structure TupleFrames (p : X) (hp : ∀ i, p ∈ tupleOpen A j i)
    (e : X.presheaf.stalk p ≃+* S) (d : ℤ × ℤ) where
  M : X.Modules
  u : ∀ i, Γ(M,tupleOpen A j i)
  transition : ∀ i l, Γ(X,tupleOpen A j i ⊓ tupleOpen A j l)
  ratio : ∀ i l, e (X.presheaf.germ (tupleOpen A j i ⊓ tupleOpen A j l) p
      ⟨hp i,hp l⟩ (transition i l)) * chartFactor h t d i = chartFactor h t d l
  frame : ∀ i l, M.presheaf.map (homOfLE
      (inf_le_left : tupleOpen A j i ⊓ tupleOpen A j l ≤ tupleOpen A j i)).op (u i) =
      transition i l • M.presheaf.map (homOfLE
      (inf_le_right : tupleOpen A j i ⊓ tupleOpen A j l ≤ tupleOpen A j l)).op (u l)
  localFrame : ∀ i (V : X.Opens) (g : V ≤ tupleOpen A j i) (s : Γ(M,V)),
      ∃ a : Γ(X,V), a • M.presheaf.map (homOfLE g).op (u i) = s
  rank : ∀ (F : Type) [Field F] (x : Spec (CommRingCat.of F) ⟶ X),
      Module.finrank F (atPoint M x) = 1
  basis : ∀ (F : Type) [Field F] (x : Spec (CommRingCat.of F) ⟶ X)
      (i : J) (h : ⊤ ≤ x ⁻¹ᵁ tupleOpen A j i), fibreValue M x (u i) h ≠ 0

theorem paired_systems [Fintype J] [Encodable J] {l b : ℕ}
    (H : Fin l → S × (∀ j, A j)) (T : J → S × (∀ j, A j))
    (hh : ∀ i, H i ∈ tupleSpace A h t (1,0))
    (ht : ∀ i, T i ∈ tupleSpace A h t (b,-1))
    (pivot : ∀ j, ∃ q, (H q).1 = (↑(h j) : S)⁻¹)
    (units : ∀ j, IsUnit ((T j).2 j)) (c : ℕ)
    (cover : iSup (tupleOpen A j) = ⊤)
    (p : X) (hp : ∀ i, p ∈ tupleOpen A j i) (e : X.presheaf.stalk p ≃+* S)
    (realize : ∀ i (a : A i), e (X.presheaf.germ _ p (hp i) (chartLift (j i) a)) = (a : S))
    (P : TupleFrames A h t j p hp e (((b+c : ℕ) : ℤ),0))
    (Q : TupleFrames A h t j p hp e (((b+c : ℕ) : ℤ),-1)) (i : J) :
    ∃ (B : ChartSystem (j i) (posCoords A H i b c))
      (C : ChartSystem (j i) (negCoords A H T i c)),
      B.M = P.M ∧ C.M = Q.M ∧
      (∀ x : X, ∃ k, spansAt B.M (B.s k) x trivial) ∧
      (∀ x : X, ∃ k, spansAt C.M (C.s k) x trivial) := by
  obtain ⟨pm,qm,pu,qu,pc,qc⟩ := ordered_tuples A h t H T hh ht pivot units c
  rw [← funext (pc i),← funext (qc i)]
  obtain ⟨B,hB,gB⟩ := generated_tuple A h t j _ _ pm pu cover p hp e realize
    P.M P.u P.transition P.ratio P.frame P.localFrame P.rank P.basis i
  obtain ⟨C,hC,gC⟩ := generated_tuple A h t j _ _ qm qu cover p hp e realize
    Q.M Q.u Q.transition Q.ratio Q.frame Q.localFrame Q.rank Q.basis i
  exact ⟨B,C,hB,hC,gB,gC⟩
end
end Q473Plus.Effect.Payload
