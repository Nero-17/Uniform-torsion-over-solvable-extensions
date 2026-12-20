import AtlasComponentTree
import AtlasAffineReduction
import AtlasDropBase
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry PrimeSpectrum Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {K : Type} [Field K]

theorem atlasClosedRank (a : Ranked K) {Y : Scheme.{0}}
    (j : Y ⟶ a.family.X) [IsClosedImmersion j] :
    ∃ b : Ranked K, b.family = ⟨Y,a.family.B,j ≫ a.family.π,a.family.t,
      a.family.base,j ⁻¹' a.family.total⟩ ∧ b.r = a.r ∧ b.d = a.d := by
  refine ⟨⟨⟨Y,a.family.B,j ≫ a.family.π,a.family.t,a.family.base,j ⁻¹' a.family.total⟩,
    a.r,a.d,a.base_dim,?_⟩,rfl,rfl,rfl⟩
  intro b hb
  let f : ↥(Subtype.val ⁻¹' (j ⁻¹' a.family.total) : Set ↥((j ≫ a.family.π) ⁻¹' {b})) →
      ↥(Subtype.val ⁻¹' a.family.total : Set ↥(a.family.π ⁻¹' {b})) := fun x =>
    ⟨⟨j x.val.val,x.val.property⟩,x.property⟩
  have emb : IsInducing f := by
    apply IsInducing.subtypeVal.of_comp_iff.mp
    apply IsInducing.subtypeVal.of_comp_iff.mp
    exact j.isEmbedding.isInducing.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
  exact lt_of_le_of_lt emb.topologicalKrullDim_le (a.fibre_dim b hb)

theorem atlasClosedRecurse (a : Ranked K) {Y : Scheme.{0}}
    (j : Y ⟶ a.family.X) [IsClosedImmersion j]
    (Z : Set ↥a.family.B) (im : Set.range (j ≫ a.family.π) ⊆ Z)
    {D : ℕ} (hd : D < a.d) (small : topologicalKrullDim ↥Z < D)
    (good : a.family.FibreAt ℂ)
    (ih : ∀ c : Smaller rank a, c.val.family.FibreAt ℂ → ∃ m, Tree c.val m) :
    ∃ p : Strata (Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩),
      handles ⟨a,trivial⟩ {a.family with total := a.family.total ∩ Set.range j} p ∧
      ∀ c ∈ Machine.support p, ∃ m, Tree c.val.val m := by
  obtain ⟨b,hb,hr,hd'⟩ := atlasClosedRank a j
  let G : GeometricFamily K := ⟨Y,a.family.B,j ≫ a.family.π,a.family.t,
    a.family.base,j ⁻¹' a.family.total⟩
  have prop : G.FibreAt ℂ := good.immersion (G := G) j (inferInstanceAs (IsImmersion j))
    (𝟙 a.family.B) (Category.comp_id (j ≫ a.family.π)).symm
  have drop : ∃ c : Smaller rank b, c.val.family.FibreAt ℂ ∧
      ∀ n, G.occurs n → n = 0 ∨ c.val.family.occurs n := by
    have h : ∃ W : Set ↥b.family.B, Set.range b.family.π ⊆ W ∧ topologicalKrullDim ↥W < D := by
      rw [hb]
      exact ⟨Z,im,small⟩
    obtain ⟨W,hW,dW⟩ := h
    have gb : b.family.FibreAt ℂ := by rw [hb]; exact prop
    obtain ⟨c,gc,lift⟩ := atlasDropBase b W hW (hd.trans_eq hd'.symm) dW gb
    rw [hb] at lift
    exact ⟨c,gc,lift⟩
  obtain ⟨c,gc,lift⟩ := drop
  have less := c.property
  change Prod.Lex (· < ·) (· < ·) (c.val.r,c.val.d) (b.r,b.d) at less
  rw [hr,hd'] at less
  let u : Smaller (measure (fun _ : Ranked K => True)) ⟨a,trivial⟩ :=
    ⟨⟨c.val,trivial⟩,less⟩
  refine ⟨.recurse u,fun n h => .recurse (lift n (atlasClosedSamples a.family j n h)),?_⟩
  intro v hv
  have eq : v = u := by simpa [Machine.support] using hv
  subst v
  exact ih ⟨c.val,less⟩ gc

#print axioms atlasClosedRecurse
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
