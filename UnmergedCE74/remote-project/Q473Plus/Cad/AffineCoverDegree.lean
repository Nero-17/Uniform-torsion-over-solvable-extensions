import Q473Plus.Cad.GlobalDegree
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Countable k]
  {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
  {S X Γ : Type} [TopologicalSpace S] [IrreducibleSpace S]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem affine_cover_degree (pt : X → S) (E : X → IntermediateField F Ω)
    [∀ x, FiniteDimensional F (E x)]
    (τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Γ) (cont : ∀ x, Continuous (τ x))
    (lang : Uniform) (t : Set k) (ht : AlgebraicIndepOn ℚ id t)
    (K : IntermediateField (IntermediateField.adjoin ℚ t) k)
    [IsGalois K k] (r : ℕ) (hr : Module.rank (IntermediateField.adjoin ℚ t) K ≤ r)
    (d : ℕ)
    {J : Type} [Finite J] (U : J → Set S) (op : ∀ i, IsOpen (U i))
    (hn : ∀ i, (U i).Nonempty) (cov : ∀ z, ∃ i, z ∈ U i)
    (models : ∀ i, ∀ m, 0 < m → m ≤ d →
      ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I) (_ : TopologicalSpace C)
        (_ : NoetherianSpace C)
        (cfg : {x : ↥(pt ⁻¹' U i) // Module.finrank F (E x.val) = m} → C)
        (e : ∀ x : {x : ↥(pt ⁻¹' U i) // Module.finrank F (E x.val) = m},
          (E x.val.val →ₐ[F] Ω) ≃ Fin m),
        MarkedSpectrum p I cfg (fun x => (⟨pt x.val.val,x.val.property⟩ : ↥(U i)))
          (fun x => E x.val.val) (fun x => τ x.val.val)
          (fun x => (configurationRep (E x.val.val) (e x) (τ x.val.val)).range) t K) :
    ∃ R : Set (Subgroup Γ), R.Finite ∧
      (∀ x, Module.finrank F (E x) ≤ d → ∃ H ∈ R, ∃ a : Γ,
        (τ x).range = H.map (MulAut.conj a).toMonoidHom) ∧
      ∃ (Z : Set S) (b : ℕ), IsClosed Z ∧ Z ≠ univ ∧
        (∀ x, Module.finrank F (E x) ≤ d → pt x ∉ Z → IsOpen ((τ x).range : Set Γ)) ∧
        ∀ x, Module.finrank F (E x) ≤ d → IsOpen ((τ x).range : Set Γ) →
          (τ x).range.index ≤ b := by


  classical
  have irr (i : J) : IrreducibleSpace ↥(U i) :=
    isIrreducible_iff_irreducibleSpace.mp ⟨hn i,
      PreirreducibleSpace.isPreirreducible_univ.open_subset (op i) (subset_univ _)⟩
  have sub (i : J) := global_arithmetic_degree (p := p)
    (fun x : ↥(pt ⁻¹' U i) => (⟨pt x.val,x.property⟩ : ↥(U i)))
    (fun x => E x.val) (fun x => τ x.val) (fun x => cont x.val)
    lang t ht K r hr d (models i)
  choose R fin rep Z b cl proper good idx using sub
  have finite := Set.finite_iUnion fin
  have classes (x : X) (hx : Module.finrank F (E x) ≤ d) :
      ∃ H ∈ ⋃ i, R i, ∃ a : Γ, (τ x).range = H.map (MulAut.conj a).toMonoidHom := by
    obtain ⟨i,hi⟩ := cov (pt x)
    obtain ⟨H,hH,ha⟩ := rep i ⟨x,hi⟩ hx
    exact ⟨H,mem_iUnion.mpr ⟨i,hH⟩,ha⟩
  obtain ⟨bound,hb⟩ := conjugacy_index_bound (fun x => (τ x).range)
    (fun x => Module.finrank F (E x) ≤ d) _ finite classes
  obtain ⟨i,_⟩ := cov (Classical.arbitrary S)
  let V := (Subtype.val : ↥(U i) → S) '' (Z i)ᶜ
  have hv : IsOpen V := (op i).isOpenMap_subtype_val _ (cl i).isOpen_compl
  have ne : V.Nonempty := (Set.nonempty_compl.mpr (proper i)).image _
  refine ⟨_,finite,classes,Vᶜ,bound,hv.isClosed_compl,?_,?_,hb⟩
  · exact Set.nonempty_compl.mp (by simpa using ne)
  · intro x hx h
    obtain ⟨z,hz,hx'⟩ := (show pt x ∈ V from not_not.mp h)
    have hu : pt x ∈ U i := hx' ▸ z.property
    exact good i ⟨x,hu⟩ hx ((show z = (⟨pt x,hu⟩ : ↥(U i)) from Subtype.ext hx') ▸ hz)
end Q473Plus.Cad
