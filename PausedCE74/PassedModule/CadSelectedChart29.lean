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
theorem FramedSpectrum.selected_chart29 [Countable k] [IsGalois F Ω] {p : ℕ} [Fact p.Prime]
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
        ∀ x₀ : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)), ∀ N : ℕ → Subgroup G, Antitone N →
          (∀ j, IsOpen (N j : Set G)) →
          Tendsto (fun j => ((L x₀ ⊔ N j).comap D.subtype).index) atTop atTop →
      ∃ (j : ℕ) (n σ : ℕ) (Y : Set (Fin n → k)) (S : Type) (_ : CommRing S)
        (_ : IsDomain S) (_ : Algebra R S) (_ : Module.Finite R S)
        (q : MvPolynomial (Fin n) k →+* S) (ev : (Fin n → k) → S →+* k),
        n ≤ σ ∧ Module.rank (IntermediateField.adjoin ℚ t) K ≤ σ ∧
        CutOutInWeight σ Y ∧ (∃ e, Dominates e Y) ∧
        (∀ y ∈ Y, ∀ P, ev y (q P) = eval y P) ∧
        L x₀ ≤ L x₀ ⊔ N j ∧ ∃ y ∈ points (K : Set k) Y, ∀ r, ev y (algebraMap R S r) = base x₀ r := by
  intro Z hz dense
  obtain ⟨U,R,ring,dom,cnt,G,compact,D,L,base,hd,hc,hs,marked,opens,cover⟩ :=
    (ch.marked.incidence d hk) Z hz dense
  refine ⟨U,R,ring,dom,cnt,G,compact,D,L,base,hd,hc,hs,marked,opens,?_⟩
  intro x₀ N anti op grow
  let T := fun j => L x₀ ⊔ N j
  have opened : ∀ j, IsOpen (T j : Set G) := by
    intro j
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have ho : IsOpen ((fun z : G => g⁻¹ * z) ⁻¹' (N j : Set G)) :=
      (op j).preimage (continuous_const.mul continuous_id)
    apply Filter.mem_of_superset (ho.mem_nhds (show g⁻¹ * g ∈ N j by simp))
    intro z hz'
    have mem : g⁻¹ * z ∈ T j := (show N j ≤ T j from le_sup_right) hz'
    simpa using (T j).mul_mem hg mem
  have fin : ∀ j, (T j).FiniteIndex := by
    intro j
    haveI : Finite (G ⧸ T j) := Subgroup.quotient_finite_of_isOpen _ (opened j)
    exact (T j).finiteIndex_of_finite_quotient
  have proj : ∀ j, ∀ g : G, ∃ y ∈ T j, y⁻¹ * g ∈ D := by
    intro j g
    obtain ⟨y,hy,hg⟩ := hs x₀ g
    exact ⟨y,(show L x₀ ≤ T j from le_sup_left) hy,hg⟩
  obtain ⟨j,n,b,Y,A,cr,da,alg,ft,q,ev,hn,hb,cut,domY,evals,lift⟩ :=
    cover T (fun _ _ h => sup_le_sup le_rfl (anti h)) (fun j => (T j).isClosed_of_isOpen (opened j)) fin proj grow
  exact ⟨j,n,b,Y,A,cr,da,alg,ft,q,ev,hn,hb,cut,domY,evals,le_sup_left,lift x₀ le_sup_left⟩

end Q473Plus.Cad
