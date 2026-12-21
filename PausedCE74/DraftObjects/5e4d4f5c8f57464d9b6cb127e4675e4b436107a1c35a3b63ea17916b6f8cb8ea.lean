import MainCartierOff96
import DivisorAtlas172
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Q473Plus.Effect.Payload
namespace Cartier473

theorem componentDense97 {X : Type*} [TopologicalSpace X]
    (fin : (irreducibleComponents X).Finite)
    (cover : ∀ x : X, ∃ C ∈ irreducibleComponents X, x ∈ C)
    {Z : Set X} (dense : Dense Z) (C : Set X) (hc : C ∈ irreducibleComponents X) :
    ∃ x ∈ C, x ∈ Z := by
  classical
  have aux (s : Finset (Set X)) (hs : ∀ D ∈ s, D ∈ irreducibleComponents X ∧ D ≠ C) :
      ∃ W : Set X, IsOpen W ∧ (C ∩ W).Nonempty ∧ ∀ D ∈ s, Disjoint W D := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨x,hx⟩ := hc.1.1
      exact ⟨Set.univ,isOpen_univ,⟨x,hx,trivial⟩,by simp⟩
    | @insert D s hd ih =>
      obtain ⟨hD,ne⟩ := hs D (Finset.mem_insert_self _ _)
      obtain ⟨W,op,meet,dis⟩ := ih (fun E hE => hs E (Finset.mem_insert_of_mem hE))
      have nd : ¬ C ⊆ D := fun h => ne (Set.Subset.antisymm (hc.2 hD.1 h) h)
      obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp nd
      have oo := (isClosed_of_mem_irreducibleComponents D hD).isOpen_compl
      refine ⟨W ∩ Dᶜ,op.inter oo,?_,?_⟩
      · obtain ⟨y,hy,hw,hn⟩ := hc.1.2 W Dᶜ op oo meet ⟨x,hx,hx'⟩
        exact ⟨y,hy,hw,hn⟩
      · intro E hE
        rcases Finset.mem_insert.mp hE with rfl | h
        · exact Set.disjoint_left.mpr fun _ hw he => hw.2 he
        · exact (dis E h).mono_left Set.inter_subset_left
  obtain ⟨W,op,⟨x,_,hx⟩,dis⟩ := aux (fin.toFinset.erase C) (by
    intro D hd
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hd
    exact ⟨fin.mem_toFinset.mp h,ne⟩)
  obtain ⟨y,hw,hz⟩ := dense.exists_mem_open op ⟨x,hx⟩
  obtain ⟨D,hD,hy⟩ := cover y
  have eq : D = C := by
    by_contra ne
    exact Set.disjoint_left.mp (dis D (Finset.mem_erase.mpr ⟨ne,fin.mem_toFinset.mpr hD⟩)) hw hy
  exact ⟨y,eq ▸ hy,hz⟩

set_option backward.isDefEq.respectTransparency false in
theorem mainCartierDense97 {X D S B : Scheme.{0}} [IsAffine S] {ι : Type}
    (d : D ⟶ X) (i : X ⟶ S ⨯ projective ι) [IsClosedImmersion d] [IsClosedImmersion i]
    (f : X ⟶ B) [Smooth f] [AlgebraicGeometry.IsIntegral B]
    (N : ℕ) (hN : 0 < N) (F : Finset ι) (a : ι → Γ(S,⊤)) :
    let U := fun j => cover06 i (standard_open09 S j)
    let H : MvPolynomial ι Γ(S,⊤) := ∑ k ∈ F, MvPolynomial.C (a k) * MvPolynomial.X k
    (∀ j, (d.ker.ideal (U j)) ^ (2*N) =
      Ideal.span ({chart_eval24 i j H} : Set Γ(X,(U j).1))) →
    (irreducibleComponents X).Finite →
    (∀ x : X, ∃ C ∈ irreducibleComponents X, x ∈ C) →
    Dense ((d.ker.support : Set X)ᶜ) →
    ∀ (x : X) (V : X.affineOpens) (hx : x ∈ V.1),
      ∃ b : X.presheaf.stalk x,
        Ideal.map (X.presheaf.germ V.1 x hx).hom (d.ker.ideal V) = Ideal.span {b} ∧
        Function.Injective (fun t : X.presheaf.stalk x => b * t) := by
  intro U H power fin cover dense
  exact mainCartierOff96 d i f N hN F a power (componentDense97 fin cover dense)
#print axioms mainCartierDense97
end Cartier473
