import Q473StrataLiftJ

namespace Q473Plus.Effect.FiniteProof.Strat22
open AlgebraicGeometry Topology Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

theorem restrictEffectiveOpen {K : Type} [Field K] {H : GeometricFamily K}
    (h : Good H) (W : Set ↥H.B) (hw : IsOpen W) :
    Good {H with base := H.base ∩ W} := by
  obtain ⟨a,rfl,ha⟩ := h
  let F : GeometricFamily K := {a.family with base := a.family.base ∩ W}
  have le : F.base ⊆ a.family.base := Set.inter_subset_left
  have emb : IsInducing (Set.inclusion le) := by
    constructor
    exact (induced_compose (f := Set.inclusion le)
      (g := (Subtype.val : ↥a.family.base → ↥a.family.B))).symm
  let b : Ranked K := ⟨F,a.r,a.d,lt_of_le_of_lt emb.topologicalKrullDim_le a.base_dim,
    fun x hx => a.fibre_dim x hx.1⟩
  have base : AtlasFiniteSet (X:=a.family.B) F.base := by
    obtain ⟨I,fi,U,Z,eq⟩ := ha.base
    refine ⟨I,fi,fun i => U i ⊓ (⟨W,hw⟩ : a.family.B.Opens),Z,?_⟩
    intro x
    change (x ∈ a.family.base ∧ x ∈ W) ↔ ∃ i, (x ∈ U i ∧ x ∈ W) ∧ x ∈ Z i
    rw [eq x]
    constructor
    · rintro ⟨⟨i,hu,hz⟩,hW⟩
      exact ⟨i,⟨hu,hW⟩,hz⟩
    · rintro ⟨i,⟨hu,hW⟩,hz⟩
      exact ⟨⟨i,hu,hz⟩,hW⟩
  have inc := closure_mono le
  have ce : IsInducing (Set.inclusion inc) := by
    constructor
    exact (induced_compose (f := Set.inclusion inc)
      (g := (Subtype.val : ↥(closure a.family.base) → ↥a.family.B))).symm
  exact ⟨b,rfl,ha.good,ha.t,ha.π,ha.compact,ha.compactBase,base,ha.total,
    lt_of_le_of_lt ce.topologicalKrullDim_le ha.dim⟩

theorem denominatorRestrictedLex {K S : Type} [Field K] [CommRing S]
    {G H : GeometricFamily K} (h : Good H) {s : ℕ}
    (small : s < (size G).1) (parent : H.B → G.B) (cp : Continuous parent)
    (irr : ∀ b ∈ H.base, IrreducibleSpace ↥(G.π ⁻¹' {parent b}))
    (dim : ∀ b ∈ H.base, topologicalKrullDim ↥(G.π ⁻¹' {parent b}) ≤ s)
    (B : S) (chart : G.X → PrimeSpectrum S) (cont : Continuous chart)
    (op : IsOpenMap G.π) (η : G.X) (nz : B ∉ (chart η).asIdeal)
    (ι : H.X → G.X) (emb : IsInducing ι)
    (overBase : ∀ y : H.X, G.π (ι y) = parent (H.π y))
    (closed : ∀ y ∈ H.total, B ∈ (chart (ι y)).asIdeal) :
    ∃ V : Set G.B, IsOpen V ∧ G.π η ∈ V ∧
      parent '' (H.base ∩ parent ⁻¹' V) ⊆ V ∧
      (Dense H.base → Dense (parent ⁻¹' V) → Dense (H.base ∩ parent ⁻¹' V)) ∧
      (let F : GeometricFamily K := {H with base := H.base ∩ parent ⁻¹' V}
       Good F ∧ (size F).1 < (size G).1 ∧ Prod.Lex (· < ·) (· < ·) (size F) (size G)) := by
  obtain ⟨V,hv,pt,live,_⟩ := denominatorOpenLex21 h small parent irr dim B chart cont op η nz ι emb overBase closed
  have hw := hv.preimage cp
  have good := restrictEffectiveOpen h _ hw
  refine ⟨V,hv,pt,?_,?_,good,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  · intro d dw
    rw [dense_iff_inter_open]
    intro U hu ne
    obtain ⟨x,hx,hv'⟩ := (dense_iff_inter_open.mp dw) U hu ne
    obtain ⟨z,hz,hd⟩ := (dense_iff_inter_open.mp d) (U ∩ parent ⁻¹' V) (hu.inter hw) ⟨x,hx,hv'⟩
    exact ⟨z,hz.1,hd,hz.2⟩
  · exact denominatorFibreLex21 good small parent (fun b hb => irr b hb.1)
      (fun b hb => dim b hb.1) B chart cont (fun b hb => live _ hb.2) ι emb overBase closed

end Q473Plus.Effect.FiniteProof.Strat22
