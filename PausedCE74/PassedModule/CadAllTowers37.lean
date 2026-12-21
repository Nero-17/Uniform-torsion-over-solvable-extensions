import Q473Plus.Cad.FramedSpectrum
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open MvPolynomial Set Filter Topology NormedSpace TopologicalSpace
namespace Q473Plus.Cad
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]



variable {F Ω S Γ : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace S]
  [Group Γ] [TopologicalSpace Γ]

set_option maxHeartbeats 2000000 in
theorem FramedSpectrum.all_towers37 [Countable k] [IsGalois F Ω] {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → S}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Γ}
    {t : Set k} {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    [IsGalois K k] {ι : Type} {e : ∀ x, (E x →ₐ[F] Ω) ≃ ι}
    (ch : FramedSpectrum p I cfg pt E τ e t K)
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
        (∀ r : R, r ≠ 0 → ∃ V : Set C, IsOpen V ∧ ((Z : Set C) ∩ V).Nonempty ∧
          ∀ x, cfg x ∈ (Z : Set C) ∩ V →
            ∃ h : cfg x ∈ (Z : Set C) ∩ U, base ⟨x,h⟩ r ≠ 0) ∧
        ∀ T : ℕ → Subgroup G, Antitone T →
          (∀ j, IsClosed (T j : Set G)) → (∀ j, (T j).FiniteIndex) →
          (∀ j, ∀ g : G, ∃ y ∈ T j, y⁻¹ * g ∈ D) →
          Tendsto (fun j => ((T j).comap D.subtype).index) atTop atTop →
          ∀ l : ℕ, ∃ j ≥ l, ∃ (n σ : ℕ) (Y : Set (Fin n → k)) (S : Type) (_ : CommRing S)
        (_ : IsDomain S) (_ : Algebra R S) (_ : Module.Finite R S)
        (q : MvPolynomial (Fin n) k →+* S) (ev : (Fin n → k) → S →+* k),
        n ≤ σ ∧ Module.rank (IntermediateField.adjoin ℚ t) K ≤ σ ∧
        CutOutInWeight σ Y ∧ (∃ e, Dominates e Y) ∧
        (∀ y ∈ Y, ∀ P, ev y (q P) = eval y P) ∧
        ∀ x, L x ≤ T j → ∃ y ∈ points (K : Set k) Y,
          ∀ r, ev y (algebraMap R S r) = base x r := by
  intro Z hz dense
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,L,base,hd,hc,hs,marked,opens,cover⟩ :=
    (ch.marked.incidence d hk) Z hz dense
  refine ⟨U,R,ring,dom,cnt,G,compact,D,L,base,hd,hc,hs,marked,opens,?_⟩
  intro T anti cl fin proj grow l
  have shift : Tendsto (fun j : ℕ => j + l) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    exact (eventually_ge_atTop m).mono (fun j hj => hj.trans (Nat.le_add_right j l))
  obtain ⟨j,n,b,Y,A,cr,da,alg,ft,q,ev,hn,hb,cut,domY,evals,lift⟩ :=
    cover (fun j => T (j + l)) (fun _ _ h => anti (Nat.add_le_add_right h l))
      (fun j => cl (j + l)) (fun j => fin (j + l)) (fun j => proj (j + l))
      (grow.comp shift)
  exact ⟨j+l,Nat.le_add_left l j,n,b,Y,A,cr,da,alg,ft,q,ev,hn,hb,cut,domY,evals,lift⟩

end Q473Plus.Cad
