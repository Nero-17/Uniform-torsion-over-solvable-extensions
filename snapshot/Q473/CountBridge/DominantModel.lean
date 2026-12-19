import Q473.CountBridge.ProjectiveSpread
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
namespace Q473.CountBridge

private theorem locally_constant_membership {X : Type*} [TopologicalSpace X]
    [IrreducibleSpace X] {s : Set X} (hs : IsConstructible s) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ (V ⊆ s ∨ V ⊆ sᶜ) := by
  induction hs using IsConstructible.empty_union_induction with
  | open_retrocompact U hU _ =>
    rcases U.eq_empty_or_nonempty with rfl | hn
    · exact ⟨Set.univ, isOpen_univ, Set.univ_nonempty, Or.inr (by simp)⟩
    · exact ⟨U, hU, hn, Or.inl Set.Subset.rfl⟩
  | union s _ t _ hs ht =>
    obtain ⟨U, ho, hn, h⟩ := hs
    obtain ⟨V, vo, vn, v⟩ := ht
    refine ⟨U ∩ V, ho.inter vo, nonempty_preirreducible_inter ho vo hn vn, ?_⟩
    rcases h with h | h
    · exact Or.inl fun _ hx => Or.inl (h hx.1)
    rcases v with v | v
    · exact Or.inl fun _ hx => Or.inr (v hx.2)
    exact Or.inr fun _ hx he => he.elim (h hx.1) (v hx.2)
  | compl s _ h =>
    obtain ⟨V, ho, hn, h⟩ := h
    exact ⟨V, ho, hn, by rw [compl_compl]; exact h.symm⟩

theorem dominant_contains_open {U Z : Scheme.{0}} [IrreducibleSpace Z]
    [CompactSpace Z] [QuasiSeparatedSpace Z] (p : U ⟶ Z) [IsDominant p]
    [LocallyOfFinitePresentation p] [QuasiCompact p] :
    ∃ V : Set Z, IsOpen V ∧ V.Nonempty ∧ V ⊆ Set.range p := by
  have h : IsConstructible (Set.range p) := by
    simpa only [Set.image_univ] using p.isConstructible_image IsConstructible.univ
  obtain ⟨V, ho, hn, hV⟩ := locally_constant_membership h
  rcases hV with hV | hV
  · exact ⟨V, ho, hn, hV⟩
  obtain ⟨x, hx, hp⟩ := dense_iff_inter_open.mp p.denseRange V ho hn
  exact (hV hx hp).elim

variable {k : Type} [Field k] {D : Scheme.{0}}

/-- A finite presentation over a finitely generated domain. Only the
total morphism is required to be dominant. -/
structure DominantModel (δ : D ⟶ ptSpec k) where
  R : Type
  [ring : CommRing R]
  [domain : IsDomain R]
  [alg : Algebra k R]
  [finiteType : Algebra.FiniteType k R]
  U : Scheme.{0}
  Z : Scheme.{0}
  [irreducible : IrreducibleSpace Z]
  [compact : CompactSpace Z]
  [qs : QuasiSeparatedSpace Z]
  z : Z ⟶ Spec (CommRingCat.of R)
  smooth : Smooth z
  i : U ⟶ pullback δ (Spec.algebraMap k R)
  openImm : IsOpenImmersion i
  p : U ⟶ Z
  dominant : IsDominant p
  presentation : LocallyOfFinitePresentation p
  qc : QuasiCompact p
  commutes : p ≫ z = i ≫ pullback.snd δ (Spec.algebraMap k R)
  a : R
  ne : a ≠ 0
  fibers : ∀ (L : Type) [Field L] [Algebra k L] [FiniteDimensional k L]
    (φ : R →ₐ[k] L), φ a ≠ 0 →
    let f := pullback.snd z (Spec.map (CommRingCat.ofHom φ.toRingHom))
    SmoothGeneralType f ∧ ClosedProjective f

theorem DominantModel.spread {δ : D ⟶ ptSpec k} (M : DominantModel δ) :
    Nonempty (ProjectiveSpread δ) := by
  let := M.ring
  let := M.domain
  let := M.alg
  let := M.finiteType
  let := M.irreducible
  let := M.compact
  let := M.qs
  have := M.smooth
  have := M.dominant
  have := M.presentation
  have := M.qc
  obtain ⟨V, ho, hn, hV⟩ := dominant_contains_open M.p
  exact ⟨⟨M.R, M.U, M.Z, M.z, M.i, M.openImm, M.p, M.commutes, V, ho, hV,
    M.z '' V, M.z.isOpenMap V ho, hn.image M.z, Set.Subset.rfl, M.a, M.ne, M.fibers⟩⟩

def DominantSpreading (k : Type) [Field k] : Prop :=
  ∀ (D : Scheme.{0}) (δ : D ⟶ ptSpec k), LocallyOfFiniteType δ → QuasiCompact δ →
    IsSeparated δ → ∀ [Algebra k ℂ], ComplexMap δ → Nonempty (DominantModel δ)

theorem DominantSpreading.geometric (input : DominantSpreading k) : GeometricSpread k := by
  intro D δ ft qc sep alg h
  exact (input D δ ft qc sep h).elim DominantModel.spread

end Q473.CountBridge
