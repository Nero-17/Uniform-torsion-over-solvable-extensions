import Q473Plus.Effect.SimultaneousCut
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {J : Type} [Fintype J]
  (V : J → X.Opens) (hv : ∀ i, IsAffineOpen (V i))
  (p : X) (hp : ∀ i, p ∈ V i)
  (r : ∀ _ : J, ∀ j, Γ(X,V j))
  (eq : ∀ i j, V j ⊓ V i = X.basicOpen (r i j))

theorem full_unit {W : X.Opens} (s : Γ(X,W)) (hs : X.basicOpen s = W) : IsUnit s := by
  have h : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le s)).op s) :=
    X.toRingedSpace.isUnit_res_basicOpen s
  have q := h.map (X.presheaf.map (homOfLE hs.ge).op).hom
  change IsUnit (X.presheaf.map (homOfLE hs.ge).op
    (X.presheaf.map (homOfLE (X.basicOpen_le s)).op s)) at q
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp,Subsingleton.elim (_ ≫ _) (𝟙 _),
    X.presheaf.map_id] at q
  exact q

include hv eq in
theorem refine_cuts (s : ∀ i, Γ(X,V i)) (hs : ∀ i, p ∈ X.basicOpen (s i)) :
    ∃ d : J → ℕ, ∃ a : ∀ _ : J, ∀ j, Γ(X,X.basicOpen (s j)),
      (∀ i j, X.basicOpen (a i j) = X.basicOpen (s j) ⊓ X.basicOpen (s i)) ∧
      (∀ i, IsUnit (a i i)) ∧
      ∀ i j, X.presheaf.germ _ p (hs j) (a i j) = X.presheaf.germ _ p (hp i) (s i) *
        X.presheaf.germ _ p (hp j) (r i j) ^ d i := by
  choose d b hb using fun i => simultaneous_cut V hv p hp r eq i (s i)
  let g := fun j => homOfLE (X.basicOpen_le (s j))
  let a := fun i j => X.presheaf.map (g j).op (b i j)
  have cuts (i j) : X.basicOpen (a i j) = X.basicOpen (s j) ⊓ X.basicOpen (s i) := by
    unfold a
    rw [Scheme.basicOpen_res,(hb i j).1,← inf_assoc,inf_eq_left.mpr (X.basicOpen_le _)]
  refine ⟨d,a,cuts,fun i => full_unit _ ((cuts i i).trans (inf_idem _)),fun i j => ?_⟩
  exact (ConcreteCategory.congr_hom (X.presheaf.germ_res (g j) p (hs j)) (b i j)).trans
    (hb i j).2
end
end Q473Plus.Effect.Payload
