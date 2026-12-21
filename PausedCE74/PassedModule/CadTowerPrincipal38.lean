import CadAllTowers37
import Q473Plus.Cad.NumberFieldCad
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]



variable {F Ω S Γ : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace S]
  [Group Γ] [TopologicalSpace Γ]

set_option maxHeartbeats 2000000 in
theorem FramedSpectrum.tower_principal38 [Countable k] [IsGalois F Ω] {p : ℕ} [Fact p.Prime]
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
        ∃ (r : R) (n : ℕ) (V : Set C), r ≠ 0 ∧ IsOpen V ∧
          ((Z : Set C) ∩ V).Nonempty ∧
          (∀ x, cfg x ∈ (Z : Set C) ∩ V →
            ∃ h : cfg x ∈ (Z : Set C) ∩ U, base ⟨x,h⟩ r ≠ 0) ∧
          (L '' {x | base x r ≠ 0}).Finite ∧
          ∀ x, base x r ≠ 0 → IsOpen (L x : Set G) ∧ (L x).index ≤ n := by
  intro Z hz dense
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,L,base,hd,hc,hs,marked,opens,cover⟩ :=
    ch.all_towers37 d hk Z hz dense
  obtain ⟨r,hr,n,good,fin⟩ :=
    principal_open_images G dom D hd L hc hs lang t ht K base (by
      intro T anti cl fi proj grow
      obtain ⟨j,_,data⟩ := cover T anti cl fi proj grow 0
      exact ⟨j,data⟩)
  obtain ⟨V,hv,ne,mem⟩ := opens r hr
  exact ⟨U,R,ring,dom,cnt,G,compact,D,L,base,hd,hc,hs,marked,r,n,V,hr,hv,ne,mem,fin,good⟩

end Q473Plus.Cad
