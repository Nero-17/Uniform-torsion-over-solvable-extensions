import Q473StrataTreeO
import Q473StrataChevalleyO
import Q473StrataChevalleyN
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
set_option backward.isDefEq.respectTransparency false

theorem shrinkAvoidNative30 {B : Scheme.{0}} [IsIntegral B] (W : B.Opens)
    (hw : genericPoint B ∈ W) (S : Set B) (hc : IsConstructible S)
    (avoid : genericPoint B ∉ S) :
    ∃ V : B.Opens, genericPoint B ∈ V ∧ V ≤ W ∧ ∀ b ∈ V, b ∉ S := by
  have h := avoidFiniteLocallyClosed (genericPoint B)
    (fun _ op ne => ((genericPoint_spec B).mem_open_set_iff op).mpr (by simpa using ne))
    S avoid (constructiblePieces _ hc)
  exact ⟨⟨(W : Set B) ∩ (closure S)ᶜ, W.isOpen.inter isClosed_closure.isOpen_compl⟩,
    ⟨hw,h⟩, fun _ hb => hb.1, fun _ hb hs => hb.2 (subset_closure hs)⟩

theorem genericCoverNative30 {X B : Scheme.{0}} [IsIntegral B] (p : X ⟶ B)
    [LocallyOfFinitePresentation p] [QuasiCompact p] [NoetherianSpace X]
    [CompactSpace B] [QuasiSeparatedSpace B] (W : B.Opens) (hw : genericPoint B ∈ W)
    (U : Set X) (op : IsOpen U)
    (hit : ∀ y : ↥(pullback p (B.fromSpecStalk (genericPoint B))),
      pullback.fst p (B.fromSpecStalk (genericPoint B)) y ∈ U) :
    ∃ V : B.Opens, genericPoint B ∈ V ∧ V ≤ W ∧ ∀ x : X, p x ∈ V → x ∈ U := by
  have hc : IsRetrocompact U := fun _ _ _ => NoetherianSpace.isCompact _
  have avoid : genericPoint B ∉ p '' Uᶜ := by
    rintro ⟨x,hx,he⟩
    obtain ⟨y,rfl⟩ := genericPullbackLift p x he
    exact hx (hit y)
  obtain ⟨V,hv,sub,outside⟩ := shrinkAvoidNative30 W hw _
    (p.isConstructible_image (hc.isConstructible op).compl) avoid
  refine ⟨V,hv,sub,?_⟩
  intro x hx
  by_contra hn
  exact outside _ hx ⟨x,hn,rfl⟩

theorem genericHitNative30 {X B : Scheme.{0}} [IsIntegral B] (p : X ⟶ B)
    (W : B.Opens) (hw : genericPoint B ∈ W) (U : Set X) (d : ℕ)
    (drop : ∀ {T : Type} [TopologicalSpace T]
      (g : T → ↥(pullback p (B.fromSpecStalk (genericPoint B)))), IsInducing g →
      (∀ t, pullback.fst p (B.fromSpecStalk (genericPoint B)) (g t) ∉ U) →
      topologicalKrullDim T < d)
    (hc : IsConstructible {b : B | ¬ topologicalKrullDim ↥(Subtype.val ⁻¹' Uᶜ :
      Set ↥(p ⁻¹' {b})) < d}) :
    ∃ V : B.Opens, genericPoint B ∈ V ∧ V ≤ W ∧ ∀ b ∈ V,
      ∀ (S : Set X) (C : Set ↥(Subtype.val ⁻¹' S : Set ↥(p ⁻¹' {b}))),
      d ≤ topologicalKrullDim ↥C → ∃ z ∈ C, z.val.val ∈ U := by
  let Y := pullback p (B.fromSpecStalk (genericPoint B))
  let f := pullback.fst p (B.fromSpecStalk (genericPoint B))
  let D := ↥(Subtype.val ⁻¹' Uᶜ : Set ↥(p ⁻¹' {genericPoint B}))
  let g : D → ↥Y := fun z => Classical.choose (genericPullbackLift p z.val.val z.val.property)
  have hg : ∀ z : D, f (g z) = z.val.val :=
    fun z => Classical.choose_spec (genericPullbackLift p z.val.val z.val.property)
  have ind : IsInducing g := by
    apply (IsInducing.of_comp_iff f.isEmbedding.isInducing).mp
    have eq : (fun y : Y => f y) ∘ g = fun z : D => z.val.val := funext hg
    rw [eq]
    exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have dim : topologicalKrullDim D < d := by
    apply drop g ind
    intro z
    change f (g z) ∉ U
    rw [hg]
    exact z.property
  obtain ⟨V,hv,sub,good⟩ := shrinkAvoidNative30 W hw _ hc (fun hn => hn dim)
  refine ⟨V,hv,sub,?_⟩
  intro b hb S C high
  by_contra hn
  let k : ↥C → ↥(Subtype.val ⁻¹' Uᶜ : Set ↥(p ⁻¹' {b})) :=
    fun x => ⟨x.val.val, fun hx => hn ⟨x.val,x.property,hx⟩⟩
  have hk : IsInducing k := by
    apply (IsInducing.of_comp_iff IsInducing.subtypeVal).mp
    change IsInducing (fun x : ↥C => x.val.val)
    exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
  exact good b hb (not_lt_of_ge (high.trans hk.topologicalKrullDim_le))

#print axioms genericHitNative30
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
