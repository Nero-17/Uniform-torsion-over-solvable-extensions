import Q473Plus.Cad.NumberFieldCad
import Q473Plus.Cad.BettiCharts
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace
namespace Q473Plus.Cad
local notation "Ω" => AlgebraicClosure ℚ
local notation "Qbase" => IntermediateField.adjoin ℚ (∅ : Set Ω)

variable   {S X Γ : Type} [TopologicalSpace S] [IrreducibleSpace S]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ]
  {p : ℕ} [Fact p.Prime]

set_option maxHeartbeats 1000000 in
theorem number_field_cad_bad_closure (F : IntermediateField Qbase Ω) [NumberField F] (pt : X → S) (E : X → IntermediateField F Ω)
    [∀ x, FiniteDimensional F (E x)]
    (τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Γ) (cont : ∀ x, Continuous (τ x))
    (lang : Uniform)
    (d : ℕ)
    {J : Type} [Finite J] (U : J → Set S) (op : ∀ i, IsOpen (U i))
    (hn : ∀ i, (U i).Nonempty) (cov : ∀ z, ∃ i, z ∈ U i)
    (models : ∀ i, ∀ m, 0 < m → m ≤ d →
      ∃ (I C : Type) (_ : DecidableEq I) (_ : Fintype I) (_ : TopologicalSpace C)
        (_ : NoetherianSpace C)
        (cfg : {x : ↥(pt ⁻¹' U i) // Module.finrank F (E x.val) = m} → C),
        FramedSpectrum p I cfg (fun x => (⟨pt x.val.val,x.val.property⟩ : ↥(U i)))
          (fun x => E x.val.val) (fun x => τ x.val.val)
          (fun x => Fintype.equivFinOfCardEq ((AlgHom.card F (E x.val.val) Ω).trans x.property))
          (∅ : Set Ω) F) :
    let bad := pt '' {x | Module.finrank F (E x) ≤ d ∧ ¬ IsOpen ((τ x).range : Set Γ)}
    closure bad ≠ univ ∧ IsClosed (closure bad) ∧
      (∀ x, Module.finrank F (E x) ≤ d → pt x ∉ closure bad →
        IsOpen ((τ x).range : Set Γ)) ∧
      ∃ b : ℕ, ∀ x, Module.finrank F (E x) ≤ d → IsOpen ((τ x).range : Set Γ) →
        (τ x).range.index ≤ b := by
  classical
  obtain ⟨_, _, _, Z, b, closed, proper, outside, bound⟩ :=
    number_field_cad (p := p) F pt E τ cont lang d U op hn cov models
  let bad := pt '' {x | Module.finrank F (E x) ≤ d ∧ ¬ IsOpen ((τ x).range : Set Γ)}
  have sub : bad ⊆ Z := by
    rintro _ ⟨x, ⟨deg, fail⟩, rfl⟩
    by_contra out
    exact fail (outside x deg out)
  have small := closure_minimal sub closed
  refine ⟨?_, isClosed_closure, ?_, b, bound⟩
  · intro all
    rw [all] at small
    exact proper (Set.Subset.antisymm (Set.subset_univ Z) small)
  · intro x deg out
    by_contra fail
    exact out (subset_closure (show pt x ∈ bad from ⟨x, ⟨deg, fail⟩, rfl⟩))

end Q473Plus.Cad

namespace Q473Plus.Cad
open Set TopologicalSpace

/-- On the top stratum the chart groups have uniformly bounded open
images. The transport map is retained, since it need not be open. -/
theorem betti_top_open_images {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C X A : Type} [TopologicalSpace C] [NoetherianSpace C]
    [IrreducibleSpace C] [Group A] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {pt : X → C} {M : X → Subgroup A}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    [IsGalois K k] (charts : BettiCharts p I pt M t K)
    (lang : Uniform) (ht : AlgebraicIndepOn ℚ id t)
    (d : ℕ) (hk : Module.rank (IntermediateField.adjoin ℚ t) K ≤ d) :
    ∃ (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) (f : G →* A)
      (Z : Set C) (n : ℕ), IsClosed Z ∧ Z ≠ univ ∧
      ∀ x, pt x ∉ Z → ∃ H : Subgroup G, IsOpen (H : Set G) ∧ H.index ≤ n ∧
        ∃ a : A, M x = (H.map f).map (MulAut.conj a).toMonoidHom := by
  classical
  have whole : IsIrreducible ((⊤ : Closeds C) : Set C) := by
    change IsIrreducible (Set.univ : Set C)
    refine ⟨Set.univ_nonempty, ?_⟩
    obtain ⟨h⟩ := (inferInstance : PreirreducibleSpace C)
    exact h
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,f,L,base,hd,hc,hs,tr,opens,cover⟩ :=
    (charts.toTower.toCharts d hk) ⊤ whole
  obtain ⟨r,hr,n,good,_⟩ := principal_open_images G dom D hd L hc hs lang t ht K base cover
  obtain ⟨V,hv,⟨z,_,hz⟩,mem⟩ := opens r hr
  refine ⟨G,f,Vᶜ,n,hv.isClosed_compl,?_,?_⟩
  · intro e
    exact (show z ∈ Vᶜ by rw [e]; trivial) hz
  · intro x hx
    obtain ⟨h,ne⟩ := mem x ⟨Set.mem_univ _,not_not.mp hx⟩
    exact ⟨L ⟨x,h⟩,(good ⟨x,h⟩ ne).1,(good ⟨x,h⟩ ne).2,tr ⟨x,h⟩⟩

end Q473Plus.Cad

