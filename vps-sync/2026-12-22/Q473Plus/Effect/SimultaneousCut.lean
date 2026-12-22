import Q473Plus.Effect.ClearCut
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {J : Type} [Fintype J]
  (V : J → X.Opens) (hv : ∀ i, IsAffineOpen (V i))
  (p : X) (hp : ∀ i, p ∈ V i)
  (r : ∀ _ : J, ∀ j, Γ(X,V j))
  (eq : ∀ i j, V j ⊓ V i = X.basicOpen (r i j))

include hv eq in
theorem simultaneous_cut (i : J) (s : Γ(X,V i)) :
    ∃ d : ℕ, ∃ a : ∀ j, Γ(X,V j), ∀ j,
      X.basicOpen (a j) = V j ⊓ X.basicOpen s ∧
      X.presheaf.germ _ p (hp j) (a j) = X.presheaf.germ _ p (hp i) s *
        X.presheaf.germ _ p (hp j) (r i j) ^ d := by
  classical
  let l := fun j => homOfLE (inf_le_left : V j ⊓ V i ≤ V j)
  let m := fun j => homOfLE (inf_le_right : V j ⊓ V i ≤ V i)
  choose n hn using fun j => clear_cut (hv j) (r i j) (eq i j)
    (X.presheaf.map (m j).op s)
  let d := Finset.univ.sup n
  choose a ha hb using fun j => hn j d (Finset.le_sup (Finset.mem_univ j))
  refine ⟨d,a,fun j => ⟨?_,?_⟩⟩
  · rw [hb,Scheme.basicOpen_res,inf_assoc,inf_eq_right.mpr (X.basicOpen_le s)]
  · have h : p ∈ V j ⊓ V i := ⟨hp j,hp i⟩
    have norm {W : X.Opens} (u : V j ⊓ V i ⟶ W) (z : Γ(X,W)) :
        X.presheaf.germ _ p h (X.presheaf.map u.op z) =
        X.presheaf.germ _ p (u.le h) z :=
      ConcreteCategory.congr_hom (X.presheaf.germ_res u p h) z
    rw [← norm (l j) (a j),ha,map_mul,map_pow,norm,norm]
end
end Q473Plus.Effect.Payload
