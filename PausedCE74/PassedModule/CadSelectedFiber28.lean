import CadFramedOpenJoin27
import Q473Plus.Cad.FramedSpectrum
open UniformBombieriLang.UniformPoints.PointBounds UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace TensorProduct
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]
  {F Ω Y H : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace Y]
  [Group H] [TopologicalSpace H]
variable {ι G : Type} [Group G]

set_option maxHeartbeats 2400000 in
theorem FramedSpectrum.selected_fiber28 {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → Y}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H}
    {e : ∀ x, (E x →ₐ[F] Ω) ≃ ι} {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (ch : FramedSpectrum p I cfg pt E τ e t K)
    (Z : Closeds C) (hz : IsIrreducible (Z : Set C)) :
    ∃ (U : Set C) (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p]))
      (ρ : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → (k ≃ₐ[K] k) →* G),
      IsOpen U ∧ ((Z : Set C) ∩ U).Nonempty ∧ (∀ x, Continuous (ρ x)) ∧
      ∀ x, ∃ χ : (Ω ≃ₐ[F] Ω) →* G, χ.range = (ρ x).range ∧
        ∀ N : Subgroup G, IsOpen (N : Set G) →
        ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
          (_ : MulAction G (A →ₐ[K] k)) (y : A →ₐ[K] k),
          (∀ g : G, g ∈ (ρ x).range ⊔ N ↔ g • y = y) ∧
          (∀ g, g ∈ χ.range → g • y = y) ∧
          (∀ ω : k ≃ₐ[K] k, ω.toAlgHom.comp y = y) := by
  obtain ⟨U,R,ring,dom,kr,ftR,G,compact,Γ,grp,top,sep,π,f,ρ,base,chart,hd,hc,hs,
    data,hu,hcont,dn,hker,P,fp,kp,σ,h,B,frac,levels,cover⟩ := ch Z hz
  have ne : ((Z : Set C) ∩ U).Nonempty := by
    obtain ⟨_,z⟩ := (show Dense (Set.range chart) from dn).nonempty
    obtain ⟨x,rfl⟩ := z
    exact ⟨x.val,x.property⟩
  refine ⟨U,G,ρ,hu,ne,hc,?_⟩
  intro x
  obtain ⟨χ,eq,_⟩ := data x
  refine ⟨χ,eq,?_⟩
  intro N op
  obtain ⟨incl,level⟩ := selected_cover27 χ (ρ x) eq π (hs x) N op _ cover
  obtain ⟨S,alg,finite,R₀,D,rr,ar,ft,rt,at',mt,kt,tow,ks,tow',ι,q,krs,q₀,comm,compat,normal,fib⟩ := level
  obtain ⟨A,cr,ka,act,y,ψ,trans,stab,action,fibre⟩ := fib x
  refine ⟨A,cr,ka,act,y,stab,fun g hg => (stab g).mp (incl hg),?_⟩
  intro ω
  rw [action ω]
  exact (stab _).mp (incl (eq.ge ⟨ω,rfl⟩))

end Q473Plus.Cad
