import Q473Plus.Effect.QueryProjection
namespace Q473Plus.Effect.Atlas.Query
open AlgebraicGeometry CategoryTheory Cardinal
variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [IsAlgClosed Ω]
theorem extend_countable [Countable F] [Countable E] (large : ℵ₀ < #Ω)
    (i : F →+* E) (f : F →+* Ω) : ∃ g : E →+* Ω, g.comp i = f := by
  let := i.toAlgebra
  let := f.toAlgebra
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis F E
  obtain ⟨t,ht⟩ := exists_isTranscendenceBasis F Ω
  have size : #s ≤ #t := by
    rw [← IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ ht mk_le_aleph0 large]
    exact mk_le_aleph0.trans large.le
  obtain ⟨e⟩ := size
  let A := Algebra.adjoin F (Set.range (Subtype.val : s → E))
  let v := ht.1.comp e e.injective
  let j : A →ₐ[F] Ω := (MvPolynomial.aeval ((Subtype.val : t → Ω) ∘ e)).comp
    hs.1.aevalEquiv.symm.toAlgHom
  let := j.toRingHom.toAlgebra
  let : Module.IsTorsionFree A Ω := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    intro x y hxy
    apply hs.1.aevalEquiv.symm.injective
    exact v hxy
  let : Algebra.IsAlgebraic A E := hs.isAlgebraic
  let g : E →ₐ[A] Ω := IsAlgClosed.lift
  refine ⟨g.toRingHom, ?_⟩
  ext x
  exact (g.commutes (algebraMap F A x)).trans (j.commutes x)

set_option maxHeartbeats 600000 in
theorem lift_geometric {X Y : Scheme.{0}} (p : X ⟶ Y) (large : ℵ₀ < #Ω)
    (x : Spec (CommRingCat.of Ω) ⟶ Y) (w : X) (hw : p w = x (IsLocalRing.closedPoint Ω))
    [Countable (X.residueField w)] :
    ∃ y : Spec (CommRingCat.of Ω) ⟶ X, y ≫ p = x ∧ y (IsLocalRing.closedPoint Ω) = w := by
  have factor : ∃ f : Y.residueField (p w) ⟶ CommRingCat.of Ω,
      Spec.map f ≫ Y.fromSpecResidueField (p w) = x := by
    rw [hw]
    exact ⟨_,Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField Ω Y x⟩
  obtain ⟨f,hf⟩ := factor
  let : Countable (Y.residueField (p w)) :=
    Function.Injective.countable (p.residueFieldMap w).hom.injective
  obtain ⟨g,hg⟩ := extend_countable large (p.residueFieldMap w).hom f.hom
  have e : p.residueFieldMap w ≫ CommRingCat.ofHom g = f := by
    ext z
    exact DFunLike.congr_fun hg z
  refine ⟨Spec.map (CommRingCat.ofHom g) ≫ X.fromSpecResidueField w,?_,?_⟩
  · rw [Category.assoc, ← p.SpecMap_residueFieldMap_fromSpecResidueField,
      ← Spec.map_comp_assoc]
    exact (congrArg (fun a => Spec.map a ≫ Y.fromSpecResidueField (p w)) e).trans hf
  · exact Scheme.fromSpecResidueField_apply (X := X) w
      (Spec.map (CommRingCat.ofHom g) (IsLocalRing.closedPoint Ω))

variable {R k : Type} [Field k] [Algebra k Ω]

theorem projection_lift (large : ℵ₀ < #Ω)
    (W : ℕ → Scheme.{0}) (p : ∀ i, W (i+1) ⟶ W i)
    (small : ∀ i (w : W (i+1)), Countable ((W (i+1)).residueField w))
    (c : R → k) (width : ℕ → ℕ) (chart : ∀ i, Query R (Fin (width i)))
    (graph : ∀ i, Query R (Fin (width (i+1)) ⊕ Fin (width i)))
    (point : ∀ i, (Fin (width i) → Ω) → ↥(W i) → Prop)
    (coords : ∀ i, (Fin (width i) → Ω) → (Spec (CommRingCat.of Ω) ⟶ W i) → Prop)
    (read : ∀ i x z, holds c (chart i) x → point i x z →
      ∃ t, coords i x t ∧ t (IsLocalRing.closedPoint Ω) = z)
    (write : ∀ i x t, holds c (chart i) x → coords i x t →
      ∀ y : Spec (CommRingCat.of Ω) ⟶ W (i+1), y ≫ p i = t →
        ∃ v, holds c (chart (i+1)) v ∧ coords (i+1) v y)
    (edge : ∀ i x t v y, coords i x t → coords (i+1) v y → y ≫ p i = t →
      holds c (graph i) (Sum.elim v x))
    (underlying : ∀ i v y, coords i v y → point i v (y (IsLocalRing.closedPoint Ω))) :
    ∀ i x z, holds c (chart i) x → point i x z → ∀ w, p i w = z →
      ∃ v, holds c (graph i) (Sum.elim v x) ∧ holds c (chart (i+1)) v ∧ point (i+1) v w := by
  intro i x z hx hz w hw
  obtain ⟨t,ht,he⟩ := read i x z hx hz
  let : Countable ((W (i+1)).residueField w) := small i w
  obtain ⟨y,hy,hp⟩ := lift_geometric (p i) large t w (hw.trans he.symm)
  obtain ⟨v,hv,hc⟩ := write i x t hx ht y hy
  exact ⟨v,edge i x t v y ht hc hy,hv,hp ▸ underlying _ _ _ hc⟩
theorem countable_essential {A B : Type} [CommRing A] [CommRing B] [Countable A]
    (f : A →+* B) (hf : f.EssFiniteType) : Countable B := by
  let := f.toAlgebra
  obtain ⟨s,hs⟩ := (Algebra.essFiniteType_iff A B).mp hf
  rw [Algebra.adjoin_eq_range] at hs
  let eval : MvPolynomial (↥(s : Set B)) A →ₐ[A] B := MvPolynomial.aeval Subtype.val
  have rep (b : B) : ∃ p q : MvPolynomial (↥(s : Set B)) A,
      IsUnit (eval p) ∧ eval q = b * eval p := by
    obtain ⟨t,⟨p,rfl⟩,ht,⟨q,hq⟩⟩ := hs b
    exact ⟨p,q,ht,hq⟩
  choose p q h using rep
  apply Function.Injective.countable (f := fun b => (p b,q b))
  intro b d e
  obtain ⟨hp,hq⟩ := Prod.mk.inj e
  apply (h b).1.mul_right_cancel
  rw [← (h b).2,hq,hp,(h d).2]

theorem residue_countable {X : Scheme.{0}} [Countable k]
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] (x : X) :
    Countable (X.residueField x) := by
  let : Countable ((Spec (CommRingCat.of k)).presheaf.stalk (f x)) := by
    have h : f x = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [h]
    let e := stalkClosedPointIso (CommRingCat.of k)
    apply Function.Injective.countable (f := e.hom)
    intro b d hbd
    exact (ConcreteCategory.congr_hom e.hom_inv_id b).symm.trans
      ((congrArg (fun z => e.inv z) hbd).trans (ConcreteCategory.congr_hom e.hom_inv_id d))
  let : Countable (X.presheaf.stalk x) :=
    countable_essential _ (LocallyOfFiniteType.stalkMap f x)
  exact (X.residue_surjective x).countable

end Q473Plus.Effect.Atlas.Query
