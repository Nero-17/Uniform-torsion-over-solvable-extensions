import Q473Plus.LevelProduct
open Q473Plus.Effect.KernelPoint Matrix CategoryTheory
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety Q473.DepthBridge
namespace Q473Plus
variable {K : Type} [Field K] [NumberField K] {m : ℕ} (A : AbelianVariety K)
local notation "V₃" => (Fin (2*m) → ZMod 3)
local notation "F₃" => Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3)
local notation "T₃" => sections A 3 1 (geometricSpec K)
local notation "L" => AlgebraicClosure K
variable {J : Type} (R : J → Type) [∀ i, CommRing (R i)] [∀ i, Algebra ℚ (R i)]
    (σ : ∀ i, Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3) →* (R i ≃ₐ[ℚ] R i))
structure OneMarking where
  base : V₃ ≃+ T₃
  i : J
  value : R i →ₐ[ℚ] L
  rational : ∀ s : L ≃ₐ[K] L, ∃ u : F₃,
    (∀ z, base (u.val *ᵥ z) = (specAction s ≫
      (show geometricSpec K ⟶ torsionScheme A 3 1 from base z))) ∧
    ∀ r, s (value r) = value (σ i u r)

variable {A R σ}
set_option maxHeartbeats 1500000 in
noncomputable def OneMarking.allFrames (M : OneMarking A R σ) : LevelData A R σ := by
  classical
  let a := M.base
  let orbit (g : F₃) (z : V₃) := a (g.val *ᵥ z)
  have inj : Function.Injective orbit := by
    intro g h eq
    exact Units.ext (Matrix.ext_of_mulVec_single fun i => a.injective (congrFun eq _))
  have all (b : V₃ ≃+ T₃) : ∃ g, orbit g = ⇑b := by
    obtain ⟨j,hj⟩ := marking_torsor a.symm
    exact ⟨j b,funext fun z => by unfold orbit; rw [hj,a.apply_symm_apply]⟩
  let idOf := Function.invFun orbit
  have left (g : F₃) : idOf (orbit g) = g := Function.leftInverse_invFun inj g
  let value (i : J) : R i → L := if h : i = M.i then fun r => M.value (h ▸ r) else fun _ => 0
  have hs (s : L ≃ₐ[K] L) : ∃ u : F₃,
      (∀ z, orbit u z = (specAction s ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from a z))) ∧
      ∀ i r, s (value i r) = value i (σ i u r) := by
    obtain ⟨u,hu,he⟩ := M.rational s
    refine ⟨u,hu,?_⟩
    intro i r
    by_cases eq : i = M.i
    · subst i
      simpa only [value,dite_eq_left] using he r
    · simp [value,eq]
  refine ⟨fun i b r => value i (σ i (idOf b) r),?_,?_,?_⟩
  · intro b
    refine ⟨M.i,M.value.comp (σ M.i (idOf b)).toAlgHom,?_⟩
    intro r
    simp [value]
  · intro i b s r
    obtain ⟨g,hg⟩ := all b
    obtain ⟨u,hu,he⟩ := hs s
    have eq : (fun z => (specAction s ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from b z)) : V₃ → T₃) =
        orbit (u*g) := by
      funext z
      rw [← hg]
      unfold orbit
      rw [Units.val_mul,← Matrix.mulVec_mulVec]
      exact (hu _).symm
    rw [eq,left,← hg,left,he,map_mul]
    rfl
  intro i b u r
  obtain ⟨g,hg⟩ := all b
  have eq : (fun z => b (u.val *ᵥ z)) = orbit (g*u) := by
    funext z
    rw [← hg]
    unfold orbit
    rw [Units.val_mul,← Matrix.mulVec_mulVec]
  rw [eq,left,← hg,left,map_mul]
  rfl
end Q473Plus
namespace Q473Plus
variable {K : Type} [Field K] [NumberField K] {m : ℕ} (A : AbelianVariety K)
local notation "V₃" => (Fin (2*m) → ZMod 3)
local notation "F₃" => Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3)
local notation "T₃" => sections A 3 1 (geometricSpec K)
local notation "L" => AlgebraicClosure K
variable {J : Type} (R : J → Type) [∀ i, CommRing (R i)] [∀ i, Algebra ℚ (R i)]
    (σ : ∀ i, Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3) →* (R i ≃ₐ[ℚ] R i))
theorem marking_exists (analytic : GeometricUniformisation) (dim : A.dim = m)
    (fine : ∀ a : V₃ ≃+ T₃, ∃ (i : J) (y : R i →ₐ[ℚ] L),
      ∀ (s : L ≃ₐ[K] L) (u : F₃),
      (∀ z, a (u.val *ᵥ z) = (specAction s ≫
        (show geometricSpec K ⟶ torsionScheme A 3 1 from a z))) →
      ∀ r, s (y r) = y (σ i u r)) : Nonempty (OneMarking A R σ) := by
  obtain ⟨a,_,_,stable⟩ := stable_frame_orbit A analytic dim
  obtain ⟨i,y,hy⟩ := fine a
  refine ⟨⟨a,i,y,?_⟩⟩
  intro s
  obtain ⟨u,⟨hu,_⟩,_⟩ := stable s
  exact ⟨u,hu,hy s u hu⟩
end Q473Plus
