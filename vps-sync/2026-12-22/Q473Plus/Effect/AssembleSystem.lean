import Q473Plus.Effect.GlueSections
namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry
noncomputable section
variable {X : Scheme.{0}} {J : Type} {n : ℕ}
  (M : X.Modules) (U : J → X.Opens) (u : ∀ j, Γ(M,U j))
  (r : ∀ j, Fin n → Γ(X,U j))

theorem point_chart (cover : iSup U = ⊤) {F : Type} [Field F]
    (x : Spec (CommRingCat.of F) ⟶ X) : ∃ i, ⊤ ≤ x ⁻¹ᵁ U i := by
  let p : Spec (CommRingCat.of F) := ⟨⊥, inferInstance⟩
  have hp : x.base p ∈ iSup U := by rw [cover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hp
  refine ⟨i, fun q _ => ?_⟩
  have eq : q = p := Subsingleton.elim _ _
  rw [eq]
  exact hi

theorem assemble_system {R : Type} [CommRing R] (j : Spec (CommRingCat.of R) ⟶ X)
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
    Nonempty (ChartSystem j z) := by
  obtain ⟨s, res⟩ := glue_sections M U u r cover compat
  refine ⟨⟨M,s,⟨U a,hj,u a,r a,res a,coords⟩,rank,?_⟩⟩
  intro F _ x
  obtain ⟨i,h⟩ := point_chart U cover x
  exact local_nonzero M U u r x s i h (basis F x i h) (unit i) (res i)
end
end Q473Plus.Effect.Payload
