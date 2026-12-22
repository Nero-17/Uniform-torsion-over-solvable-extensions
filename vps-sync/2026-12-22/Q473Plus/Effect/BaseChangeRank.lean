import Q473Plus.Effect.RankedTower
import Q473Plus.Effect.ClosedSupport
import Q473Plus.Effect.ClosedFactor
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {K : Type} [Field K] (F : GeometricFamily K) {Z : Scheme.{0}} (j : Z ⟶ F.B)

noncomputable def rebase : GeometricFamily K where
  B := Z
  X := pullback j F.π
  π := pullback.fst j F.π
  t := j ≫ F.t
  base := j ⁻¹' F.base
  total := pullback.snd j F.π ⁻¹' F.total

variable {b : Spec (CommRingCat.of K) ⟶ F.B}
    (c : Spec (CommRingCat.of K) ⟶ Z) (hc : c ≫ j = b)
include hc in
theorem rebaseValid (hb : F.valid b) : (F.rebase j).valid c := by
  refine ⟨?_,?_⟩
  · change c ≫ j ≫ F.t = _
    rw [← Category.assoc,hc,hb.1]
  · change (c ≫ j) (IsLocalRing.closedPoint K) ∈ F.base
    rw [hc]
    exact hb.2

noncomputable def rebasePoints : F.points b ↪ (F.rebase j).points c where
  toFun x := ⟨pullback.lift c x.val (hc.trans x.property.1.symm), by
    constructor
    · exact pullback.lift_fst _ _ _
    · change (pullback.lift c x.val (hc.trans x.property.1.symm) ≫ pullback.snd j F.π) (IsLocalRing.closedPoint K) ∈ F.total
      rw [pullback.lift_snd]
      exact x.property.2⟩
  inj' := by
    intro x y eq
    have h := congrArg (fun t : (F.rebase j).points c => t.val ≫ pullback.snd j F.π) eq
    apply Subtype.ext
    exact (pullback.lift_snd c x.val (hc.trans x.property.1.symm)).symm.trans (h.trans (pullback.lift_snd c y.val (hc.trans y.property.1.symm)))

theorem rebaseOccurs (hb : F.valid b) (d : Spec (CommRingCat.of K) ⟶ Z)
    (hd : d ≫ j = b) {k : ℕ} (s : Fin k ↪ F.points b) : (F.rebase j).occurs k :=
  ⟨d,F.rebaseValid j d hd hb,⟨s.trans (F.rebasePoints j d hd)⟩⟩
#print axioms rebaseOccurs
end Q473Plus.Effect.Payload.GeometricFamily
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry
theorem closedPoint_lift {K : Type} [Field K] {Z B : Scheme.{0}}
    (j : Z ⟶ B) [IsClosedImmersion j] (b : Spec (CommRingCat.of K) ⟶ B)
    (h : b (IsLocalRing.closedPoint K) ∈ Set.range j) :
    ∃ c : Spec (CommRingCat.of K) ⟶ Z, c ≫ j = b := by
  letI : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of K)) := by
    rw [affine_isReduced_iff]
    change _root_.IsReduced K
    infer_instance
  apply closed_factor b j
  rintro _ ⟨x, rfl⟩
  have hx : x = IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
  rw [hx]
  exact h
end Q473Plus.Effect.Payload.GeometricFamily
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Scheme.IdealSheafData
variable {K : Type} [Field K] (F : GeometricFamily K) {Z : Scheme.{0}} (j : Z ⟶ F.B)

theorem rebaseDim [IsPreimmersion j] (b : Z) :
    topologicalKrullDim ↥(Subtype.val ⁻¹' (F.rebase j).total :
      Set ↥((F.rebase j).π ⁻¹' {b})) ≤
    topologicalKrullDim ↥(Subtype.val ⁻¹' F.total : Set ↥(F.π ⁻¹' {j b})) := by
  let f : ↥(Subtype.val ⁻¹' (F.rebase j).total : Set ↥((F.rebase j).π ⁻¹' {b})) →
      ↥(Subtype.val ⁻¹' F.total : Set ↥(F.π ⁻¹' {j b})) := fun x =>
    ⟨⟨pullback.snd j F.π x.val.val,by
      change (pullback.snd j F.π ≫ F.π) x.val.val = j b
      rw [← pullback.condition]
      exact congrArg j (show pullback.fst j F.π x.val.val = b from x.val.property)⟩,x.property⟩
  have emb : IsInducing f := by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    apply IsInducing.subtypeVal.of_comp_iff.mp
    exact (pullback.snd j F.π).isEmbedding.isInducing.comp
      (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
  exact emb.topologicalKrullDim_le

noncomputable def closedRebase (S : TopologicalSpace.Closeds F.B) : GeometricFamily K :=
  F.rebase (vanishingIdeal S).subschemeι

theorem closedRebaseOccurs (S : TopologicalSpace.Closeds F.B)
    {b : Spec (CommRingCat.of K) ⟶ F.B} (hb : F.valid b)
    (mem : b (IsLocalRing.closedPoint K) ∈ S) {k : ℕ} (s : Fin k ↪ F.points b) :
    (F.closedRebase S).occurs k := by
  obtain ⟨c,hc⟩ := closedPoint_lift (vanishingIdeal S).subschemeι b (by
    rw [range_subschemeι,coe_support_vanishingIdeal]; exact mem)
  exact F.rebaseOccurs _ hb c hc s

theorem closedRebaseDim (S : TopologicalSpace.Closeds F.B) :
    topologicalKrullDim (F.closedRebase S).B ≤ topologicalKrullDim ↥S := by
  let j := (vanishingIdeal S).subschemeι
  let f : (vanishingIdeal S).subscheme → ↥S := fun x => ⟨j x, by
    have mem := Set.mem_range_self (f := j) x
    rw [show Set.range j = (S : Set F.B) by
      rw [show j = (vanishingIdeal S).subschemeι from rfl, range_subschemeι, coe_support_vanishingIdeal]] at mem
    exact mem⟩
  have emb : IsInducing f := IsInducing.subtypeVal.of_comp_iff.mp j.isEmbedding.isInducing
  exact emb.topologicalKrullDim_le

#print axioms rebaseDim
#print axioms closedRebaseOccurs
#print axioms closedRebaseDim
end Q473Plus.Effect.Payload.GeometricFamily
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry Scheme.IdealSheafData
variable {K : Type} [Field K] (A : Ranked K) (V : ∀ i, Set ↥(A.family.powers.W i))

noncomputable def residualBase (op : IsOpen (V 0)) : TopologicalSpace.Closeds A.family.B :=
  ⟨(inv (A.family.powers.q 0) ⁻¹' V 0)ᶜ,
    (op.preimage (inv (A.family.powers.q 0)).continuous).isClosed_compl⟩

theorem residualBaseDim [IrreducibleSpace A.family.B] {d : ℕ}
    (dim : topologicalKrullDim A.family.B ≤ d) (op : IsOpen (V 0)) (ne : (V 0).Nonempty) :
    topologicalKrullDim (A.family.closedRebase (A.residualBase V op)).B < d := by
  refine lt_of_le_of_lt (A.family.closedRebaseDim _) (complement_dim_lt dim
    (op.preimage (inv (A.family.powers.q 0)).continuous) ?_)
  obtain ⟨x,hx⟩ := ne
  refine ⟨A.family.powers.q 0 x,?_⟩
  change inv (A.family.powers.q 0) (A.family.powers.q 0 x) ∈ V 0
  rw [← Scheme.Hom.comp_apply,IsIso.hom_inv_id]
  exact hx

noncomputable def reducedBaseChild [IrreducibleSpace A.family.B] (d : ℕ) (eq : A.d = d+1)
    (dim : topologicalKrullDim A.family.B ≤ d) (op : IsOpen (V 0)) (ne : (V 0).Nonempty) :
    Smaller rank A := by
  let S := A.residualBase V op
  let G := A.family.closedRebase S
  refine ⟨⟨G,A.r,d,?_,?_⟩,Prod.Lex.right _ (show d < A.d by omega)⟩
  · exact lt_of_le_of_lt (topologicalKrullDim_subspace_le G.B G.base)
      (A.residualBaseDim V dim op ne)
  · intro b hb
    exact lt_of_le_of_lt (A.family.rebaseDim (vanishingIdeal S).subschemeι b)
      (A.fibre_dim ((vanishingIdeal S).subschemeι b) hb)

theorem reducedBaseChildOccurs [IrreducibleSpace A.family.B] (d : ℕ) (eq : A.d = d+1)
    (dim : topologicalKrullDim A.family.B ≤ d) (op : IsOpen (V 0)) (ne : (V 0).Nonempty) :
    ∀ k, (A.baseChild V d eq dim op ne).val.family.occurs k →
      (A.reducedBaseChild V d eq dim op ne).val.family.occurs k := by
  rintro k ⟨b,hb,⟨s⟩⟩
  exact A.family.closedRebaseOccurs (A.residualBase V op) (b := b) ⟨hb.1,hb.2.1⟩ hb.2.2 s

theorem reducedBaseChildReduced [IrreducibleSpace A.family.B] (d : ℕ) (eq : A.d = d+1)
    (dim : topologicalKrullDim A.family.B ≤ d) (op : IsOpen (V 0)) (ne : (V 0).Nonempty) :
    AlgebraicGeometry.IsReduced (A.reducedBaseChild V d eq dim op ne).val.family.B :=
  vanishingSubscheme_reduced (A.residualBase V op)
#print axioms reducedBaseChildOccurs
#print axioms reducedBaseChildReduced
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
namespace Q473Plus.Effect.Payload.GeometricFamily
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {K : Type} [Field K] (F : GeometricFamily K) {Z : Scheme.{0}} (j : Z ⟶ F.B)
theorem smoothRebase [Smooth F.π] : Smooth (F.rebase j).π :=
  inferInstanceAs (Smooth (pullback.fst j F.π))
theorem integralRebase [GeometricallyIntegral F.π] : GeometricallyIntegral (F.rebase j).π :=
  inferInstanceAs (GeometricallyIntegral (pullback.fst j F.π))
theorem finiteTypeRebase [LocallyOfFiniteType F.t] [IsClosedImmersion j] :
    LocallyOfFiniteType (F.rebase j).t :=
  inferInstanceAs (LocallyOfFiniteType (j ≫ F.t))
#print axioms smoothRebase
#print axioms integralRebase
#print axioms finiteTypeRebase
end Q473Plus.Effect.Payload.GeometricFamily
