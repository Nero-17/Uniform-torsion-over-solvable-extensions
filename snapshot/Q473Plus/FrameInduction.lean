import Q473Plus.BettiTypes
namespace Q473Plus.Cad
noncomputable section
variable (ι Γ : Type) [Group Γ]

def permuteSlots : Equiv.Perm ι →* MulAut (ι → Γ) where
  toFun s := { s.arrowCongr (Equiv.refl Γ) with map_mul' := by intros; rfl }
  map_one' := by ext; rfl
  map_mul' := by intros; ext; rfl

abbrev Frames := SemidirectProduct (ι → Γ) (Equiv.Perm ι) (permuteSlots ι Γ)

instance frameAction : MulAction (Frames ι Γ) ι where
  smul a i := a.right i
  one_smul := by intros; rfl
  mul_smul := by intros; rfl

def frameStalk : StalkAction (Frames ι Γ) Γ ι where
  act a i := a.left (a.right i)
  one := by intros; rfl
  mul a b i := by
    change a.left (a.right (b.right i)) * b.left (a.right.symm (a.right (b.right i))) =
      a.left (a.right (b.right i)) * b.left (b.right i)
    rw [Equiv.symm_apply_apply]

variable {ι Γ} {H : Type} [Group H]

def framed (P : H →* Equiv.Perm ι) (c : H → ι → Γ)
    (h1 : ∀ i, c 1 i = 1)
    (hm : ∀ a b i, c (a*b) i = c a (P b i) * c b i) : H →* Frames ι Γ where
  toFun a := ⟨fun i => c a ((P a).symm i),P a⟩
  map_one' := by
    apply SemidirectProduct.ext
    · funext i
      exact h1 _
    · exact map_one P
  map_mul' a b := by
    apply SemidirectProduct.ext
    · funext i
      change c (a*b) ((P (a*b)).symm i) = c a ((P a).symm i) * c b ((P b).symm ((P a).symm i))
      rw [hm,map_mul]
      change c a (P b ((P b).symm ((P a).symm i))) * _ = _
      rw [Equiv.apply_symm_apply]
      rfl
    · exact map_mul P a b

theorem frame_induce (P : H →* Equiv.Perm ι) (i : ι)
    (S : Subgroup H) (fix : ∀ a, a ∈ S ↔ P a i = i)
    (trans : ∀ j, ∃ a, P a i = j) (τ : S →* Γ) :
    ∃ σ : H →* Frames ι Γ, (∀ a, σ a • i = P a i) ∧
      ∀ s : S, (frameStalk ι Γ).act (σ s) i = τ s := by
  classical
  choose t ht using trans
  let u := Function.update t i 1
  have ui : u i = 1 := Function.update_self _ _ _
  have hu (j : ι) : P (u j) i = j := by
    by_cases h : j = i
    · subst j
      rw [ui,map_one]; rfl
    · simp only [u,Function.update_of_ne h,ht]
  let v (a : H) (j : ι) : S := ⟨(u (P a j))⁻¹ * a * u j, by
    apply (fix _).mpr
    rw [map_mul,map_mul,map_inv]
    change (P (u (P a j))).symm (P a (P (u j) i)) = i
    rw [hu,Equiv.symm_apply_eq,hu]⟩
  have one (j : ι) : τ (v 1 j) = 1 := by
    have h : v 1 j = 1 := by
      apply Subtype.ext
      change (u (P 1 j))⁻¹ * 1 * u j = 1
      rw [map_one,mul_one]
      exact inv_mul_cancel _
    rw [h,map_one]
  have mul (a b : H) (j : ι) : τ (v (a*b) j) = τ (v a (P b j)) * τ (v b j) := by
    rw [← map_mul]
    apply congrArg τ
    apply Subtype.ext
    change (u (P (a*b) j))⁻¹ * (a*b) * u j =
      ((u (P a (P b j)))⁻¹ * a * u (P b j)) * ((u (P b j))⁻¹ * b * u j)
    rw [map_mul]
    change (u (P a (P b j)))⁻¹ * (a*b) * u j = _
    group
  refine ⟨framed P (fun a j => τ (v a j)) one mul,fun _ => rfl,?_⟩
  intro s
  change τ (v s.val ((P s.val).symm (P s.val i))) = _
  rw [Equiv.symm_apply_apply]
  apply congrArg τ
  apply Subtype.ext
  change (u (P s.val i))⁻¹ * s.val * u i = s.val
  rw [(fix _).mp s.property,ui,inv_one,one_mul,mul_one]
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]

theorem frame_galois (E : IntermediateField F Ω) (e : (E →ₐ[F] Ω) ≃ ι)
    (τ : (Ω ≃ₐ[E] Ω) →* Γ) :
    ∃ σ : (Ω ≃ₐ[F] Ω) →* Frames ι Γ,
      (∀ a, e (a.toAlgHom.comp E.val) = σ a • e E.val) ∧
      ∀ s : Ω ≃ₐ[E] Ω, (frameStalk ι Γ).act (σ (s.restrictScalars F)) (e E.val) = τ s := by
  let P : (Ω ≃ₐ[F] Ω) →* Equiv.Perm ι :=
    { toFun := fun a => e.symm.trans (({
        toFun := fun f => a.toAlgHom.comp f
        invFun := fun f => a.symm.toAlgHom.comp f
        left_inv := by intro f; ext x; exact a.symm_apply_apply _
        right_inv := by intro f; ext x; exact a.apply_symm_apply _ } :
        (E →ₐ[F] Ω) ≃ (E →ₐ[F] Ω)).trans e)
      map_one' := by
        ext j
        change e ((1 : Ω ≃ₐ[F] Ω).toAlgHom.comp (e.symm j)) = j
        exact e.apply_symm_apply j
      map_mul' := by
        intro a b
        ext j
        change e _ = e (a.toAlgHom.comp (e.symm (e (b.toAlgHom.comp (e.symm j)))))
        rw [e.symm_apply_apply]; rfl }
  have ev (a : Ω ≃ₐ[F] Ω) : P a (e E.val) = e (a.toAlgHom.comp E.val) := by
    change e (a.toAlgHom.comp (e.symm (e E.val))) = _
    rw [e.symm_apply_apply]
  have fix (a : Ω ≃ₐ[F] Ω) : a ∈ E.fixingSubgroup ↔ P a (e E.val) = e E.val := by
    rw [ev,e.injective.eq_iff,IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h; ext z; exact h z z.property
    · intro h z hz; exact DFunLike.congr_fun h (⟨z,hz⟩ : E)
  have trans (j : ι) : ∃ a, P a (e E.val) = j := by
    let f := e.symm j
    let a := AlgEquiv.ofBijective (f.liftNormal Ω) (Algebra.IsAlgebraic.algHom_bijective _)
    have h : a.toAlgHom.comp E.val = f := by
      ext z
      exact f.liftNormal_commutes Ω z
    exact ⟨a,by rw [ev,h]; exact e.apply_symm_apply _⟩
  obtain ⟨σ,hs,hc⟩ := frame_induce P (e E.val) E.fixingSubgroup fix trans
    (τ.comp E.fixingSubgroupEquiv.toMonoidHom)
  refine ⟨σ,fun a => (ev a).symm.trans (hs a).symm,?_⟩
  intro s
  exact hc (E.fixingSubgroupEquiv.symm s)
def configurationRep (E : IntermediateField F Ω) (e : (E →ₐ[F] Ω) ≃ ι)
    (τ : (Ω ≃ₐ[E] Ω) →* Γ) : (Ω ≃ₐ[F] Ω) →* Frames ι Γ :=
  (frame_galois E e τ).choose
end
end Q473Plus.Cad

namespace Q473Plus
open Cad Q473.PrimeBridge TopologicalSpace Q473.ModelBridge
variable {p g : ℕ} [Fact p.Prime]
local notation "Ambient" => Matrix.GeneralLinearGroup (FourPairs (Fin (2*g))) ℤ_[p]

theorem betti_of_configuration {Y : Type} {M : Y → Subgroup Ambient}
    {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {t : Set k}
    {K : IntermediateField (IntermediateField.adjoin ℚ t) k}
    {I C ι F Ω : Type} [DecidableEq I] [Fintype I]
    [TopologicalSpace C] [NoetherianSpace C] [Finite ι]
    [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    (cfg : Y → C) (E : Y → IntermediateField F Ω)
    (e : ∀ x, (E x →ₐ[F] Ω) ≃ ι)
    (τ : ∀ x, (Ω ≃ₐ[E x] Ω) →* Ambient)
    (eq : ∀ x, (τ x).range = M x)
    (charts : BettiCharts p I cfg (fun x => (configurationRep (E x) (e x) (τ x)).range) t K) :
    BettiRealization M t K := by
  exact ⟨I,inferInstance,inferInstance,C,Frames ι Ambient,ι,inferInstance,inferInstance,
    inferInstance,inferInstance,frameAction ι Ambient,F,Ω,inferInstance,inferInstance,
    inferInstance,cfg,frameStalk ι Ambient,E,fun x => configurationRep (E x) (e x) (τ x),
    τ,e,eq,fun x => (frame_galois (E x) (e x) (τ x)).choose_spec.1,
    fun x => (frame_galois (E x) (e x) (τ x)).choose_spec.2,charts⟩
end Q473Plus
