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
theorem FramedSpectrum.selected_joint30 {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → Y}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H}
    {e : ∀ x, (E x →ₐ[F] Ω) ≃ ι} {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    [IsGalois K k] (ch : FramedSpectrum p I cfg pt E τ e t K)
    (Z : Closeds C) (hz : IsIrreducible (Z : Set C)) :
    ∃ (U : Set C) (R : Type) (_ : CommRing R) (_ : Algebra k R) (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p]))
      (ρ : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → (k ≃ₐ[K] k) →* G)
      (base : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → R →ₐ[k] k),
      IsOpen U ∧ ((Z : Set C) ∩ U).Nonempty ∧ (∀ x, Continuous (ρ x)) ∧
      ∀ x, ∃ χ : (Ω ≃ₐ[F] Ω) →* G, χ.range = (ρ x).range ∧
        ∀ N : Subgroup G, IsOpen (N : Set G) →
        ∃ (R₀ D : Type) (_ : CommRing R₀) (_ : Algebra K R₀) (_ : Algebra.FiniteType K R₀)
          (_ : CommRing D) (_ : Algebra R₀ D) (_ : Module.Finite R₀ D)
          (_ : Algebra K D) (_ : IsScalarTower K R₀ D)
          (q₀ : k ⊗[K] R₀ ≃ₐ[k] R) (A : Type) (_ : CommRing A) (_ : Algebra K A)
          (_ : MulAction G (A →ₐ[K] k)) (y : A →ₐ[K] k) (ψ : D →ₐ[K] A)
          (u : A →ₐ[K] K) (z : D →ₐ[K] K),
          (∀ g : G, g ∈ (ρ x).range ⊔ N ↔ g • y = y) ∧
          (∀ g, g ∈ χ.range → g • y = y) ∧
          (∀ ω : k ≃ₐ[K] k, ω.toAlgHom.comp y = y) ∧
          (∀ b, (u b : k) = y b) ∧ z = u.comp ψ ∧
          (∀ b, (z b : k) = y (ψ b)) ∧
          (∀ a, (z (algebraMap R₀ D a) : k) = base x (q₀ (1 ⊗ₜ[K] a))) := by
  obtain ⟨U,R,ring,dom,kr,ftR,G,compact,Γ,grp,top,sep,π,f,ρ,base,chart,hd,hc,hs,
    data,hu,hcont,dn,hker,P,fp,kp,σ,h,B,frac,levels,cover⟩ := ch Z hz
  have ne : ((Z : Set C) ∩ U).Nonempty := by
    obtain ⟨_,z⟩ := (show Dense (Set.range chart) from dn).nonempty
    obtain ⟨x,rfl⟩ := z
    exact ⟨x.val,x.property⟩
  refine ⟨U,R,ring,kr,G,ρ,base,hu,ne,hc,?_⟩
  intro x
  obtain ⟨χ,eq,_⟩ := data x
  refine ⟨χ,eq,?_⟩
  intro N op
  obtain ⟨incl,level⟩ := selected_cover27 χ (ρ x) eq π (hs x) N op _ cover
  obtain ⟨S,alg,finite,R₀,D,rr,ar,ft,rt,at',mt,kt,tow,ks,tow',ι,q,krs,q₀,comm,compat,normal,fib⟩ := level
  obtain ⟨A,cr,ka,act,y,ψ,trans,stab,action,fibre⟩ := fib x
  have fixed : ∀ ω : k ≃ₐ[K] k, ω.toAlgHom.comp y = y := by
    intro ω
    rw [action ω]
    exact (stab _).mp (incl (eq.ge ⟨ω,rfl⟩))
  obtain ⟨u,hu'⟩ := descend_fiber y (fun ω b => DFunLike.congr_fun (fixed ω) b)
  refine ⟨R₀,D,rr,ar,ft,rt,at',mt,kt,tow,q₀,A,cr,ka,act,y,ψ,u,u.comp ψ,
    stab,fun g hg => (stab g).mp (incl hg),fixed,hu',rfl,fun b => hu' (ψ b),?_⟩
  intro a
  exact (hu' (ψ (algebraMap R₀ D a))).trans (fibre a)

end Q473Plus.Cad
