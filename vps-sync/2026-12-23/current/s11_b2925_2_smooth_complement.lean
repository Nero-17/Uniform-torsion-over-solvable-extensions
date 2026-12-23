import Q473Plus.Effect.SmoothPower
import Q473Plus.Effect.AffineDimension
import Q473Plus.Effect.ClosedOverOpen

namespace Q473.CE74.Complement2925
open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Order
open AlgebraicGeometry.Scheme.IdealSheafData
open Q473Plus.Effect.Payload Q473Plus.Effect.Payload.GeometricFamily

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}}
variable (f : X ⟶ Spec (CommRingCat.of K))

def Piece (s : Set X) : Prop :=
  ∃ (Y : Scheme.{0}) (j : Y ⟶ X), IsIntegral Y ∧ ConnectedSpace Y ∧
    IsImmersion j ∧ Smooth (j ≫ f) ∧ Set.range j = s ∧
    topologicalKrullDim Y < topologicalKrullDim X ∧
    ∀ x : Spec (CommRingCat.of K) ⟶ X, x ≫ f = 𝟙 _ →
      x (IsLocalRing.closedPoint K) ∈ s →
      ∃ y : Spec (CommRingCat.of K) ⟶ Y, y ≫ j = x ∧ y ≫ j ≫ f = 𝟙 _

def Partition (s : Set X) : Prop :=
  ∃ A : Set (Set X), A.Finite ∧ A.Pairwise (fun a b => Disjoint a b) ∧
    (∀ a ∈ A, Piece f a) ∧ ⋃₀ A = s

private theorem join {s t : Set X} (a : Partition f s) (b : Partition f t)
    (d : Disjoint s t) : Partition f (s ∪ t) := by
  obtain ⟨A,fa,pa,qa,rfl⟩ := a
  obtain ⟨B,fb,pb,qb,rfl⟩ := b
  refine ⟨A ∪ B,fa.union fb,?_,?_,Set.sUnion_union A B⟩
  · intro u hu v hv ne
    rcases hu with hu|hu <;> rcases hv with hv|hv
    · exact pa hu hv ne
    · exact d.mono (Set.subset_sUnion_of_mem hu) (Set.subset_sUnion_of_mem hv)
    · exact d.symm.mono (Set.subset_sUnion_of_mem hu) (Set.subset_sUnion_of_mem hv)
    · exact pb hu hv ne
  · rintro u (h|h)
    · exact qa u h
    · exact qb u h

private theorem empty : Partition f ∅ := by
  exact ⟨∅,Set.finite_empty,by simp,by simp,by simp⟩

private theorem drop [NoetherianSpace X] {Y : Scheme.{0}} [IsIntegral Y]
    (j : Y ⟶ X) [IsImmersion j] [LocallyOfFiniteType (j ≫ f)]
    (U : X.Opens) (dense : Dense (U : Set X)) (sub : Set.range j ⊆ (U : Set X)ᶜ) :
    topologicalKrullDim Y < topologicalKrullDim X := by
  obtain ⟨n,dim,-⟩ := function_field_dimension (j ≫ f)
  rw [dim]
  by_contra! bound
  have small : topologicalKrullDim Y < n := by
    apply krullDim_lt_coe_iff.mpr
    intro l
    let q := l.map (IrreducibleCloseds.map j j.continuous)
      (IrreducibleCloseds.map_strictMono_of_isInducing j.isEmbedding.isInducing)
    obtain ⟨Z,hZ,le⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (q.last : Set X) q.last.isIrreducible
    let z : IrreducibleCloseds X := ⟨Z,hZ.1,isClosed_of_mem_irreducibleComponents Z hZ⟩
    have lt : q.last < z := by
      refine lt_of_le_not_ge le ?_
      intro back
      obtain ⟨o,op,ne,ho⟩ :=
        NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent Z hZ
      obtain ⟨x,hx,hu⟩ := dense.inter_open_nonempty o op ne
      have mem := back (ho hx)
      change x ∈ closure (j '' (l.last : Set Y)) at mem
      exact (closure_minimal ((Set.image_subset_range _ _).trans sub)
        U.isOpen.isClosed_compl mem) hu
    exact Nat.cast_le.mp ((LTSeries.length_le_krullDim (q.snoc z lt)).trans bound)
  rw [dim] at small; exact (lt_irrefl _) small

variable [LocallyOfFiniteType f] [QuasiCompact f]

theorem smooth_complement (U : X.Opens) (dense : Dense (U : Set X)) :
    Partition f (U : Set X)ᶜ := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  haveI : AlgebraicGeometry.IsNoetherian X := ⟨⟩
  have aux (Z : Closeds X) : (Z : Set X) ⊆ (U : Set X)ᶜ →
      ∀ O : X.Opens, Partition f ((Z : Set X) ∩ (O : Set X)) := by
    apply wellFounded_lt.induction Z
    clear Z
    intro Z ih sub O
    rcases eq_or_ne Z ⊥ with rfl | nz
    · simpa using empty f
    by_cases irr : IsPreirreducible (Z : Set X)
    · have hz : IsIrreducible (Z : Set X) := ⟨Closeds.coe_nonempty.2 nz,irr⟩
      let Y := (vanishingIdeal Z).subscheme
      let i : Y ⟶ X := (vanishingIdeal Z).subschemeι
      have hr : Set.range i = (Z : Set X) := by
        unfold i
        rw [range_subschemeι,coe_support_vanishingIdeal]
      have : AlgebraicGeometry.IsReduced Y := vanishingSubscheme_reduced Z
      have : IrreducibleSpace Y := by
        have : IrreducibleSpace (Set.range i) :=
          isIrreducible_iff_irreducibleSpace.mp (hr.symm ▸ hz)
        exact i.isEmbedding.toHomeomorph.symm.surjective.irreducibleSpace
          i.isEmbedding.toHomeomorph.symm.continuous
      have : IsIntegral Y := isIntegral_of_irreducibleSpace_of_isReduced Y
      have dom : IsDominant (i ≫ f) := by
        rw [isDominant_iff,DenseRange]
        intro x
        obtain ⟨y⟩ := (inferInstance : Nonempty Y)
        exact subset_closure ⟨y,Subsingleton.elim _ _⟩
      obtain ⟨V,⟨v⟩,_,sm⟩ := (dominant_nonempty_smooth (i ≫ f) (𝟙 _)).mp dom
      let R : Closeds X := ⟨i '' (V : Set Y)ᶜ,i.isClosedEmbedding.isClosedMap _
        V.isOpen.isClosed_compl⟩
      have le : (R : Set X) ⊆ (Z : Set X) := by
        rw [← hr]
        exact Set.image_subset_range _ _
      have lt : R < Z := by
        refine lt_of_le_not_ge le ?_
        intro back
        have hv : i v.val ∈ (Z : Set X) := hr ▸ Set.mem_range_self _
        obtain ⟨y,hy,e⟩ := back hv
        exact hy ((i.isEmbedding.injective e).symm ▸ v.property)
      let W : Y.Opens := V ⊓ i ⁻¹ᵁ O
      let j := W.ι ≫ i
      have eq : (Z : Set X) ∩ (O : Set X) = Set.range j ∪ ((R : Set X) ∩ (O : Set X)) := by
        rw [← hr]
        ext x
        constructor
        · rintro ⟨⟨y,rfl⟩,h⟩
          by_cases hy : y ∈ V
          · exact Or.inl ⟨⟨y,hy,h⟩,rfl⟩
          · exact Or.inr ⟨⟨y,hy,rfl⟩,h⟩
        · rintro (⟨y,rfl⟩|⟨⟨y,_,rfl⟩,h⟩)
          · exact ⟨⟨y.val,rfl⟩,y.property.2⟩
          · exact ⟨⟨y,rfl⟩,h⟩
      rw [eq]
      refine join f ?_ (ih R lt (le.trans sub) O) ?_
      · by_cases ne : Nonempty W
        · have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
          have sj : Smooth (j ≫ f) := by
            have hv : W ≤ V := inf_le_left
            have e : j ≫ f = Y.homOfLE hv ≫ V.ι ≫ i ≫ f := by
              simp only [j, ← Category.assoc, Scheme.homOfLE_ι]
            rw [e]
            infer_instance
          have incl : Set.range j ⊆ (U : Set X)ᶜ := by
            rintro _ ⟨w,rfl⟩
            apply sub
            rw [← hr]
            exact ⟨w.val,rfl⟩
          have piece : Piece f (Set.range j) := by
            refine ⟨W.toScheme,j,inferInstance,inferInstance,inferInstance,sj,rfl,
              drop f j U dense incl,?_⟩
            intro x hx mem
            obtain ⟨w,hw⟩ := mem
            obtain ⟨b,hb⟩ := closed_factor x i (by
              rintro _ ⟨a,rfl⟩
              rw [Subsingleton.elim a (IsLocalRing.closedPoint K)]
              exact ⟨w.val,hw⟩)
            have be : b (IsLocalRing.closedPoint K) = w.val := by
              apply i.isEmbedding.injective
              change (b ≫ i) _ = j w
              rw [hb,hw]
            obtain ⟨y,hy⟩ := lift_open_field_point W b (be.symm ▸ w.property)
            have fac : y ≫ j = x := by rw [show j = W.ι ≫ i from rfl,← Category.assoc,hy,hb]
            exact ⟨y,fac,by rw [← Category.assoc,fac,hx]⟩
          exact ⟨{Set.range j},Set.finite_singleton _,by simp,by simpa using piece,by simp⟩
        · have en : Set.range j = ∅ := by
            ext x
            exact ⟨fun ⟨w,_⟩ => (ne ⟨w⟩).elim,False.elim⟩
          rw [en]
          exact empty f
      · apply Set.disjoint_left.mpr
        rintro _ ⟨w,rfl⟩ ⟨⟨y,hy,e⟩,_⟩
        have he : y = w.val := i.isEmbedding.injective e
        exact hy (he.symm ▸ w.property.1)
    · simp only [isPreirreducible_iff_isClosed_union_isClosed,not_forall,not_or] at irr
      obtain ⟨a,b,ca,cb,cov,na,nb⟩ := irr
      lift a to Closeds X using ca
      lift b to Closeds X using cb
      let D : X.Opens := ⟨(O : Set X) ∩ (a : Set X)ᶜ,O.isOpen.inter a.isClosed.isOpen_compl⟩
      have eq : (Z : Set X) ∩ (O : Set X) =
          ((↑(Z ⊓ a) : Set X) ∩ (O : Set X)) ∪ ((↑(Z ⊓ b) : Set X) ∩ (D : Set X)) := by
        change _ = ((Z : Set X) ∩ a ∩ O) ∪ ((Z : Set X) ∩ b ∩ ((O : Set X) ∩ (a : Set X)ᶜ))
        grind
      rw [eq]
      refine join f (ih _ (inf_lt_left.2 na) (fun _ h => sub h.1) O)
        (ih _ (inf_lt_left.2 nb) (fun _ h => sub h.1) D) ?_
      exact Set.disjoint_left.mpr fun _ h k => k.2.2 h.1.2
  simpa using aux ⟨(U : Set X)ᶜ,U.isOpen.isClosed_compl⟩ (Set.Subset.refl _) ⊤

end Q473.CE74.Complement2925
