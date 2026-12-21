import Q473Plus.Cad.FramedSpectrum

namespace Q473Plus.Cad
open TopologicalSpace
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
  {C X : Type} [TopologicalSpace C] [NoetherianSpace C]
  {F Ω Y H : Type} [Field F] [Field Ω] [Algebra F Ω] [TopologicalSpace Y]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {ι : Type}

theorem MarkedIncidence.nonopen_index07 {G : Type} [Group G]
    {pt : X → Y} {E : IntermediateField F Ω}
    {τ : (Ω ≃ₐ[E] Ω) →* H} {σ : (Ω ≃ₐ[F] Ω) →* G}
    (model : MarkedIncidence pt E τ σ) (dense : DenseRange pt)
    (closed : IsClosed (τ.range : Set H)) (bad : ¬ IsOpen (τ.range : Set H)) :
    σ.range.index = 0 := by
  by_contra hn
  haveI : σ.range.FiniteIndex := Subgroup.finiteIndex_iff.mpr hn
  obtain ⟨R,A,ι,rr,dom,char,ra,alg,ft,act,B,e,f,g,ρ,surj,hc,hd,compat,perm,cmp,point⟩ := model
  exact bad ((DenseEvaluation.ofSpectrum (pt := pt) (τ := τ) f g compat hc hd ρ surj B σ e perm cmp
    (genericMarkedLift ρ B (e E.val) point)).open_image dense closed)

set_option maxHeartbeats 1800000 in
theorem FramedSpectrum.bad_index07 {p : ℕ} [Fact p.Prime]
    {I : Type} [DecidableEq I] [Fintype I] {cfg : X → C} {pt : X → Y}
    {E : X → IntermediateField F Ω} {τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* H}
    {e : ∀ x, (E x →ₐ[F] Ω) ≃ ι} {t : Set k}
    {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    (ch : FramedSpectrum p I cfg pt E τ e t K)
    (Z : Closeds C) (hz : IsIrreducible (Z : Set C))
    (dense : ∀ V : Set C, IsOpen V → ((Z : Set C) ∩ V).Nonempty →
      Dense (pt '' {z | ¬ IsOpen ((τ z).range : Set H) ∧ cfg z ∈ (Z : Set C) ∩ V})) :
    ∃ (U : Set C) (G : Subgroup (Matrix.GeneralLinearGroup I ℤ_[p]))
      (ρ : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)) → (k ≃ₐ[K] k) →* G),
      IsOpen U ∧ ((Z : Set C) ∩ U).Nonempty ∧ (∀ x, Continuous (ρ x)) ∧
      ∀ x : ↥(cfg ⁻¹' ((Z : Set C) ∩ U)), IsClosed ((τ x.val).range : Set H) → ¬ IsOpen ((τ x.val).range : Set H) →
        (ρ x).range.index = 0 := by
  obtain ⟨U,R,ring,dom,kr,ftR,G,compact,Γ,grp,top,sep,π,f,ρ,base,chart,hd,hc,hs,data,rest⟩ := ch Z hz
  have ne : ((Z : Set C) ∩ U).Nonempty := by
    obtain ⟨_,z⟩ := (show Dense (Set.range chart) from rest.2.2.1).nonempty
    obtain ⟨x,rfl⟩ := z
    exact ⟨x.val,x.property⟩
  refine ⟨U,G,ρ,rest.1,ne,hc,?_⟩
  intro x closed bad
  obtain ⟨χ,eq,perm,cmp,gen⟩ := data x
  rw [← eq]
  refine ((gen dense).marked (e := e x.val) perm cmp).nonopen_index07 ?_ closed bad
  intro y
  refine closure_mono ?_ (dense U rest.1 ne y)
  rintro _ ⟨z,hz',rfl⟩
  exact ⟨⟨z,hz'.2⟩,rfl⟩

end Q473Plus.Cad
