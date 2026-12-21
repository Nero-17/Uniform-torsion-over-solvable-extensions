import CadTowerPrincipal38
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]



variable {F Ω S Γ : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace S]
  [Group Γ] [TopologicalSpace Γ]

set_option maxHeartbeats 2000000 in
theorem FramedSpectrum.principal_marked_representatives39 [Countable k] [IsGalois F Ω] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → S}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Γ}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    [IsGalois K k] {ι : Type} {e : ∀ x, (E x →ₐ[F] Ω) ≃ ι}
    (ch : FramedSpectrum p I cfg pt E τ e t K)
    (lang : Uniform) (ht : AlgebraicIndepOn ℚ id t)
    (d : ℕ) (hk : Module.rank (IntermediateField.adjoin ℚ t) K ≤ d) :
    ∀ Z : Closeds C, IsIrreducible (Z : Set C) →
      (∀ U : Set C, IsOpen U → ((Z : Set C) ∩ U).Nonempty →
        Dense (pt '' {x | ¬ IsOpen ((τ x).range : Set Γ) ∧ cfg x ∈ (Z : Set C) ∩ U})) →
      ∃ (U : Set C) (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Countable R)
        (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p])) (_ : CompactSpace G) (D : Subgroup G)
        (L : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → Subgroup G)
        (base : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → R →+* k),
        IsClosed (D : Set G) ∧ (∀ x, IsClosed (L x : Set G)) ∧
        (∀ x (g : G), ∃ y ∈ L x, y⁻¹ * g ∈ D) ∧
        (∀ x, ∃ σ : (Ω ≃ₐ[F] Ω) →* G, σ.range = L x ∧
          MarkedIncidence (fun y : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) => pt y.val) (E x.val) (τ x.val) σ) ∧
        ∃ (V : Set C) (n : ℕ) (reps : Set (Subgroup G)),
          IsOpen V ∧ ((Z : Set C) ∩ V).Nonempty ∧ reps.Finite ∧
          (∀ H ∈ reps, IsOpen (H : Set G) ∧ H.index ≤ n) ∧
          ∀ x, cfg x ∈ (Z : Set C) ∩ V →
            ∃ σ : (Ω ≃ₐ[F] Ω) →* G, σ.range ∈ reps ∧
              MarkedIncidence (fun y : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) => pt y.val)
                (E x) (τ x) σ := by
  intro Z hz dense
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,L,base,hd,hc,hs,marked,r,n,V,hr,hv,ne,mem,fin,good⟩ :=
    ch.tower_principal38 lang ht d hk Z hz dense
  refine ⟨U,R,ring,dom,cnt,G,compact,D,L,base,hd,hc,hs,marked,V,n,
    L '' {x | base x r ≠ 0},hv,ne,fin,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact good x hx
  · intro x hx
    obtain ⟨h,hn⟩ := mem x hx
    obtain ⟨σ,eq,inc⟩ := marked ⟨x,h⟩
    exact ⟨σ,⟨⟨x,h⟩,hn,eq.symm⟩,inc⟩

end Q473Plus.Cad
