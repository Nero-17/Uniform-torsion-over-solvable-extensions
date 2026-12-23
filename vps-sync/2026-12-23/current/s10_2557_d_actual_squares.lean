import s10_2557_twist_cover
import s10_2557_tensor_line
import s10_2557_gamma_matching
import s10_2557_filtered_sections
import s10_2557_cartier_stalk
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct
namespace Q473.CE74.ActualSquares
open TensorLine Frames
noncomputable section
universe u
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} {F P : X.Modules} {U V : X.Opens}
structure Power (P : X.Modules) where
  app : ∀ W : X.Opens, Γ(P,W) →ₗ[Γ(X,W)] Γ(X,W)
  inj : ∀ W, Function.Injective (app W)
  natural : ∀ {W Z : X.Opens} (h : Z ≤ W) (z : Γ(P,W)),
    X.presheaf.map (homOfLE h).op (app W z) = app Z (P.presheaf.map (homOfLE h).op z)
variable (a : Power P) (s : Frame F U)
def tensorChart (P : X.Modules) (s : Frame F U) :
    Γ(P,U) ≃ₗ[Γ(X,U)] Γ(line F P,U) :=
  (chartEquiv (N := P) (s.basis U le_rfl)).trans
    (LinearEquiv.ofBijective (sectionMap F P U) (sectionTensorBijective P s.basis (by
      intro V W h k
      rw [s.natural h k, show X.presheaf.map (homOfLE k).op 1 = 1 from
        map_one (X.presheaf.map (homOfLE k).op).hom])))
theorem tensorChart_apply (z : Γ(P,U)) :
    tensorChart P s z = pure F P U (s.basis U le_rfl 1) z := rfl
def ambient : Γ(line F P,U) →ₗ[Γ(X,U)] Γ(F,U) :=
  (s.basis U le_rfl).toLinearMap.comp ((a.app U).comp (tensorChart P s).symm.toLinearMap)
theorem ambient_injective : Function.Injective (ambient a s) :=
  (s.basis U le_rfl).injective.comp ((a.inj U).comp (tensorChart P s).symm.injective)
theorem ambient_chart (z : Γ(P,U)) :
    ambient a s (tensorChart P s z) = s.basis U le_rfl (a.app U z) := by
  change s.basis U le_rfl (a.app U ((tensorChart P s).symm (tensorChart P s z))) = _
  rw [LinearEquiv.symm_apply_apply]
theorem ambient_pure (x : Γ(F,U)) (z : Γ(P,U)) :
    ambient a s (pure F P U x z) = a.app U z • x := by
  obtain ⟨r, rfl⟩ := (s.basis U le_rfl).surjective x
  have e : s.basis U le_rfl r = r • s.basis U le_rfl 1 := by
    rw [← _root_.map_smul, smul_eq_mul, mul_one]
  have p : pure F P U (s.basis U le_rfl r) z = tensorChart P s (r • z) := by
    rw [tensorChart_apply, e]
    unfold TensorLine.pure
    rw [TensorProduct.smul_tmul]
  rw [p, ambient_chart, _root_.map_smul, smul_eq_mul, mul_comm, ← smul_eq_mul, _root_.map_smul]
theorem ambient_res (h : V ≤ U) (t : Frame F V) (x : Γ(line F P,U)) :
    ambient a t ((line F P).presheaf.map (homOfLE h).op x) =
      F.presheaf.map (homOfLE h).op (ambient a s x) := by
  obtain ⟨z, rfl⟩ := (tensorChart P s).surjective x
  rw [tensorChart_apply, pure_res, ambient_pure, ambient_pure, F.map_smul, a.natural]
theorem compatible_iff {ι : Type*} (W : ι → X.Opens) (t : ∀ i, Frame F (W i))
    (x : ∀ i, Γ(line F P,W i)) :
    TopCat.Presheaf.IsCompatible (line F P).presheaf W x ↔
      TopCat.Presheaf.IsCompatible F.presheaf W (fun i => ambient a (t i) (x i)) := by
  constructor
  · intro hx i j
    let b := (t i).restrict (show W i ⊓ W j ≤ W i from inf_le_left)
    exact ((ambient_res a (t i) inf_le_left b (x i)).symm.trans
      (congrArg (ambient a b) (hx i j))).trans (ambient_res a (t j) inf_le_right b (x j))
  · intro hx i j
    let b := (t i).restrict (show W i ⊓ W j ≤ W i from inf_le_left)
    apply ambient_injective a b
    exact ((ambient_res a (t i) inf_le_left b (x i)).trans (hx i j)).trans
      (ambient_res a (t j) inf_le_right b (x j)).symm
variable {ι : Type*} {K : Type*} [Field K] (κ : K →+* Γ(X,⊤))
    (W : ι → X.Opens) (hw : ⊤ ≤ iSup W) (t : ∀ i, Frame F (W i))
    (I : ∀ i, Ideal Γ(X,W i)) (j : ℕ)
    (hr : ∀ i, LinearMap.range (a.app (W i)) = I i ^ j)

def powerCoord (J : Ideal Γ(X,U)) (h : LinearMap.range (a.app U) = J) :
    Γ(line F P,U) ≃ₗ[Γ(X,U)] J :=
  (tensorChart P s).symm.trans ((LinearEquiv.ofInjective (a.app U) (a.inj U)).trans
    (LinearEquiv.ofEq _ _ h))

theorem coord_val (J : Ideal Γ(X,U)) (h : LinearMap.range (a.app U) = J)
    (x : Γ(line F P,U)) : (powerCoord a s J h x).val = a.app U ((tensorChart P s).symm x) := rfl

def baseFrames (hw : ⊤ ≤ iSup W) (t : ∀ i, Frame F (W i)) :
    letI : Module K Γ(F,⊤) := Module.compHom _ κ
    letI : ∀ i, Algebra K Γ(X,W i) := fun i =>
      ((X.presheaf.map (homOfLE (show W i ≤ ⊤ from le_top)).op).hom.comp κ).toAlgebra
    GammaMatching.Frames K F W (fun i => Γ(X,W i)) := by
  letI : Module K Γ(F,⊤) := Module.compHom _ κ
  letI : ∀ i, Algebra K Γ(X,W i) := fun i =>
    ((X.presheaf.map (homOfLE (show W i ≤ ⊤ from le_top)).op).hom.comp κ).toAlgebra
  exact { cover := hw, scalar := κ, global_smul := fun _ _ => rfl
          basis := fun i => (t i).basis (W i) le_rfl |>.symm.toAddEquiv
          local_smul := fun i c x => _root_.map_smul ((t i).basis (W i) le_rfl).symm
            (X.presheaf.map (homOfLE le_top).op (κ c)) x }

def powerFrames (hw : ⊤ ≤ iSup W) (t : ∀ i, Frame F (W i)) (I : ∀ i, Ideal Γ(X,W i)) (j : ℕ) (hr : ∀ i, LinearMap.range (a.app (W i)) = I i ^ j) :
    letI : Module K Γ(line F P,⊤) := Module.compHom _ κ
    letI : ∀ i, Algebra K Γ(X,W i) := fun i =>
      ((X.presheaf.map (homOfLE (show W i ≤ ⊤ from le_top)).op).hom.comp κ).toAlgebra
    GammaMatching.Frames K (line F P) W (fun i => ↥(I i ^ j)) := by
  letI : Module K Γ(line F P,⊤) := Module.compHom _ κ
  letI : ∀ i, Algebra K Γ(X,W i) := fun i =>
    ((X.presheaf.map (homOfLE (show W i ≤ ⊤ from le_top)).op).hom.comp κ).toAlgebra
  exact { cover := hw, scalar := κ, global_smul := fun _ _ => rfl
          basis := fun i => (powerCoord a (t i) _ (hr i)).toAddEquiv
          local_smul := fun i c x => _root_.map_smul (powerCoord a (t i) _ (hr i))
            (X.presheaf.map (homOfLE le_top).op (κ c)) x }

theorem matching_eq (hr : ∀ i, LinearMap.range (a.app (W i)) = I i ^ j) :
    letI : Module K Γ(F,⊤) := Module.compHom _ κ
    letI : Module K Γ(line F P,⊤) := Module.compHom _ κ
    letI : ∀ i, Algebra K Γ(X,W i) := fun i =>
      ((X.presheaf.map (homOfLE (show W i ≤ ⊤ from le_top)).op).hom.comp κ).toAlgebra
    GammaMatching.matching (powerFrames a κ W hw t I j hr) =
      FilteredSections.twisted I (GammaMatching.matching (baseFrames κ W hw t)) j := by
  letI : Module K Γ(F,⊤) := Module.compHom _ κ
  letI : Module K Γ(line F P,⊤) := Module.compHom _ κ
  letI : ∀ i, Algebra K Γ(X,W i) := fun i =>
    ((X.presheaf.map (homOfLE (show W i ≤ ⊤ from le_top)).op).hom.comp κ).toAlgebra
  apply Submodule.ext
  intro x
  change x ∈ GammaMatching.matching _ ↔ FilteredSections.forget (K := K) I j x ∈
    GammaMatching.matching (baseFrames κ W hw t)
  rw [GammaMatching.mem_matching, GammaMatching.mem_matching, compatible_iff a W t]
  apply iff_of_eq
  congr 1
  funext i
  change ambient a (t i) ((powerCoord a (t i) _ (hr i)).symm (x i)) =
    (t i).basis (W i) le_rfl (x i).val
  have h := congrArg Subtype.val ((powerCoord a (t i) _ (hr i)).apply_symm_apply (x i))
  exact congrArg ((t i).basis (W i) le_rfl) h
variable {Q : X.Modules} (b : Power Q) (J : Ideal Γ(X,U))

def localInclusion (ha : LinearMap.range (a.app U) = J ^ (j+1))
    (hb : LinearMap.range (b.app U) = J ^ j) :
    Γ(line F P,U) →ₗ[Γ(X,U)] Γ(line F Q,U) :=
  (powerCoord b s _ hb).symm.toLinearMap.comp
    ((Submodule.inclusion (show J ^ (j+1) ≤ J ^ j from
      Ideal.pow_le_pow_right (Nat.le_succ j))).comp (powerCoord a s _ ha).toLinearMap)

theorem local_square (ha : LinearMap.range (a.app U) = J ^ (j+1))
    (hb : LinearMap.range (b.app U) = J ^ j) (x : Γ(line F P,U)) :
    (powerCoord b s _ hb (localInclusion a s j b J ha hb x)).val =
      (powerCoord a s _ ha x).val := by
  unfold localInclusion
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rfl

theorem local_unit (h : LinearMap.range (a.app U) = J ^ 0) (x : Γ(line F P,U)) :
    (s.basis U le_rfl).symm (ambient a s x) = (powerCoord a s _ h x).val := by
  change (s.basis U le_rfl).symm (s.basis U le_rfl (a.app U ((tensorChart P s).symm x))) = _
  rw [LinearEquiv.symm_apply_apply, coord_val]

theorem zero_bijective (h : LinearMap.range (a.app U) = J ^ 0) :
    Function.Bijective (ambient a s) := by
  refine ⟨ambient_injective a s, ?_⟩
  intro y
  obtain ⟨r, rfl⟩ := (s.basis U le_rfl).surjective y
  have hr : r ∈ LinearMap.range (a.app U) := by rw [h, pow_zero, Ideal.one_eq_top]; trivial
  obtain ⟨z, rfl⟩ := hr
  exact ⟨tensorChart P s z, ambient_chart a s z⟩

theorem actual_tensor_square (x : Γ(F,U) ⊗[Γ(X,U)] ↥(J ^ (j+1))) :
    let inc := Submodule.inclusion (show J ^ (j+1) ≤ J ^ j from
      Ideal.pow_le_pow_right (Nat.le_succ j))
    (CartierStalk.trivialize (s.basis U le_rfl).symm _ (inc.lTensor Γ(F,U) x)).val =
      (CartierStalk.trivialize (s.basis U le_rfl).symm _ x).val := by
  intro inc
  rw [CartierStalk.trivialize_natural]
  rfl
end
end Q473.CE74.ActualSquares
