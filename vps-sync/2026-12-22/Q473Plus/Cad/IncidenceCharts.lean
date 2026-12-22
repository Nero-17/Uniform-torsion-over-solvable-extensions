import Q473Plus.Cad.ArithmeticDegree
import Q473Plus.Cad.MarkedEvaluation
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]



variable {F Ω S Γ : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace S]
  [Group Γ] [TopologicalSpace Γ]

def IncidenceCharts (p : ℕ) [Fact p.Prime] (I : Type) [DecidableEq I] [Fintype I]
    (cfg : X → C) (pt : X → S) (E : X → IntermediateField F Ω)
    (τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Γ)
    (t : Set k) (K : IntermediateField (IntermediateField.adjoin ℚ t) k) : Prop :=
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
        (∀ r : R, r ≠ 0 → ∃ V : Set C, IsOpen V ∧ ((Z : Set C) ∩ V).Nonempty ∧
          ∀ x, cfg x ∈ (Z : Set C) ∩ V →
            ∃ h : cfg x ∈ (Z : Set C) ∩ U, base ⟨x,h⟩ r ≠ 0) ∧
    (∀ T : ℕ → Subgroup G, Antitone T →
      (∀ j, IsClosed (T j : Set G)) → (∀ j, (T j).FiniteIndex) →
      (∀ j, ∀ g : G, ∃ y ∈ T j, y⁻¹ * g ∈ D) →
      Tendsto (fun j => ((T j).comap D.subtype).index) atTop atTop →
      ∃ (j N σ : ℕ) (Y : Set (Fin N → k)) (S : Type) (_ : CommRing S)
        (_ : IsDomain S) (_ : Algebra R S) (_ : Module.Finite R S)
        (q : MvPolynomial (Fin N) k →+* S) (ev : (Fin N → k) → S →+* k),
        N ≤ σ ∧ Module.rank (IntermediateField.adjoin ℚ t) K ≤ σ ∧
        CutOutInWeight σ Y ∧ (∃ e, Dominates e Y) ∧
        (∀ y ∈ Y, ∀ P, ev y (q P) = eval y P) ∧
        ∀ x, L x ≤ T j → ∃ y ∈ points (K : Set k) Y,
          ∀ r, ev y (algebraMap R S r) = base x r)

theorem IncidenceCharts.toModels {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → S}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Γ}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (charts : IncidenceCharts p I cfg pt E τ t K) (lang : Uniform) (ht : AlgebraicIndepOn ℚ id t) :
    IncidenceModels cfg pt E τ := by
  intro Z hz dense
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,L,base,hd,hc,hs,marked,opens,cover⟩ := charts Z hz dense
  obtain ⟨r,hr,_,op,_⟩ := principal_open_images G dom D hd L hc hs lang t ht K base cover
  obtain ⟨V,hv,hn,mem⟩ := opens r hr
  refine ⟨V,hv,hn,?_⟩
  intro x hx
  obtain ⟨h,ne⟩ := mem x hx
  obtain ⟨σ,eq,model⟩ := marked ⟨x,h⟩
  have openσ : IsOpen (σ.range : Set G) := by rw [eq]; exact (op ⟨x,h⟩ ne).1
  exact model.toDense openσ (fun y : {z | ¬ IsOpen ((τ z).range : Set Γ) ∧ cfg z ∈ (Z : Set C) ∩ V} =>
    ⟨y.val,(mem y.val y.property.2).choose⟩)
end Q473Plus.Cad
