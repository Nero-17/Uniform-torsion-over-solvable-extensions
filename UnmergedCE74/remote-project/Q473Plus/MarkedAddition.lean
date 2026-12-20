import Q473Plus.MarkedDescent
open AlgebraicGeometry CategoryTheory Q473.Variety
namespace Q473Plus.MarkedPullback
variable {G R E : Type} [Group G] [CommRing R] [Algebra ℚ R] [Field E] [NumberField E]
    {σ : G →* (R ≃ₐ[ℚ] R)} {value : invariantAlgebra σ →ₐ[ℚ] E}
    {B : AbelianVariety E} {D : SchemeFamily σ value B}
variable {K : Type} [Field K] [NumberField K] [Algebra E K]
    {y : R →ₐ[ℚ] (AlgebraicClosure K)} {A : AbelianVariety K} (M : MarkedPullback D y A)
    (compat : ∀ r : invariantAlgebra σ, algebraMap K (AlgebraicClosure K)
      (algebraMap E K (value r)) = y r.val)
local notation "L" => AlgebraicClosure K
local notation "Ω" => Spec (CommRingCat.of L)
open CategoryTheory.Limits
noncomputable section
set_option quotPrecheck false
local notation "a" => (Spec.map (CommRingCat.ofHom (residueEmbeddingPair E K).val.2.symm.toRingHom))
local notation "b" => (Spec.map (CommRingCat.ofHom (algebraMap K L)))
local notation "P" => (pullback M.t M.t)
local notation "p₁" => (pullback.fst M.t M.t)
local notation "p₂" => (pullback.snd M.t M.t)
local notation "T" => (Over.mk ((p₁ ≫ M.t) ≫ b))
local notation "S" => (Over.mk ((p₁ ≫ M.t) ≫ a ≫ (geometricSpec E).hom))
def leftFirst : A.sections T :=
  Over.homMk (p₁ ≫ M.left) ((Category.assoc _ _ _).trans
    ((congrArg (fun f => p₁ ≫ f) M.sourceSquare.w).trans (Category.assoc _ _ _).symm))
def leftSecond : A.sections T :=
  Over.homMk (p₂ ≫ M.left) ((Category.assoc _ _ _).trans
    ((congrArg (fun f => p₂ ≫ f) M.sourceSquare.w).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (fun f => f ≫ b) (pullback.condition (f := M.t) (g := M.t)).symm))))
def sumMap : P ⟶ M.W :=
  M.sourceSquare.lift (show T ⟶ A.obj from (M.leftFirst + M.leftSecond)).left (p₁ ≫ M.t)
    (Over.w (show T ⟶ A.obj from (M.leftFirst + M.leftSecond)))
def pairMap (z w : A.Points) : Ω ⟶ P :=
  pullback.lift (M.sectionOf z) (M.sectionOf w) (by rw [section_base,section_base])
theorem pair_base (z w : A.Points) : M.pairMap z w ≫ p₁ ≫ M.t = 𝟙 Ω := by
  rw [← Category.assoc,pairMap,pullback.lift_fst,section_base]
theorem pair_sum (z w : A.Points) : M.pairMap z w ≫ M.sumMap = M.sectionOf (z+w) := by
  let u : geometricSpec K ⟶ T := Over.homMk (M.pairMap z w) (by
    change M.pairMap z w ≫ (p₁ ≫ M.t) ≫ b = b
    rw [← Category.assoc,pair_base,Category.id_comp])
  have h₁ : A.restrict u M.leftFirst = z := by
    apply Over.OverMorphism.ext
    change M.pairMap z w ≫ p₁ ≫ M.left = _
    rw [← Category.assoc,pairMap,pullback.lift_fst,section_left]; rfl
  have h₂ : A.restrict u M.leftSecond = w := by
    apply Over.OverMorphism.ext
    change M.pairMap z w ≫ p₂ ≫ M.left = _
    rw [← Category.assoc,pairMap,pullback.lift_snd,section_left]; rfl
  apply M.sourceSquare.hom_ext
  · rw [Category.assoc,sumMap,M.sourceSquare.lift_fst,section_left]
    exact congrArg (fun t : A.Points => (pointSection A t).val)
      (show A.restrict u (M.leftFirst + M.leftSecond) = z + w by rw [map_add,h₁,h₂])
  · rw [Category.assoc,sumMap,M.sourceSquare.lift_snd,pair_base,section_base]
def quotientMap (compat : ∀ r : invariantAlgebra σ, algebraMap K L
    (algebraMap E K (value r)) = y r.val) : M.W ⟶ B.obj.left :=
  D.h.lift (M.right ≫ D.π) (M.t ≫ a ≫ (geometricSpec E).hom) (by
    have e : a ≫ (geometricSpec E).hom =
        Spec.map (CommRingCat.ofHom ((algebraMap K L).comp (algebraMap E K))) := by
      change a ≫ Spec.map (CommRingCat.ofHom (algebraMap E (AlgebraicClosure E))) = _
      rw [← Spec.map_comp]
      apply congrArg Spec.map
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro r
      let i := (residueEmbeddingPair E K).val.2
      apply i.injective
      exact (i.apply_symm_apply _).trans (((residueEmbeddingPair E K).property (algebraMap E K r)).trans
        ((residueEmbeddingPair E K).val.1.commutes r)).symm
    erw [Category.assoc,← D.square,← Category.assoc,M.targetSquare.w,e,Category.assoc,Category.assoc,
      specPointEquiv_apply,specPointEquiv_apply,← Spec.map_comp,← Spec.map_comp]
    exact congrArg (fun f => M.t ≫ Spec.map f)
      (CommRingCat.hom_ext (RingHom.ext fun r => (compat r).symm)))
def atPair (r : P ⟶ M.W) (hr : r ≫ M.t = p₁ ≫ M.t) : B.sections S :=
  Over.homMk (r ≫ M.quotientMap compat) ((Category.assoc _ _ _).trans
    ((congrArg (fun f => r ≫ f) (show M.quotientMap compat ≫ B.obj.hom =
      M.t ≫ a ≫ (geometricSpec E).hom from D.h.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (fun f => f ≫ a ≫ (geometricSpec E).hom) hr))))
theorem sum_base : M.sumMap ≫ M.t = p₁ ≫ M.t := M.sourceSquare.lift_snd _ _ _
def Additive : Prop :=
  M.atPair compat M.sumMap M.sum_base =
    M.atPair compat p₁ rfl + M.atPair compat p₂ pullback.condition.symm
local notation "Z" => (Over.mk (a ≫ (geometricSpec E).hom))
def basePoint : Z ⟶ geometricSpec E := Over.homMk a rfl
def pairPoint (z w : A.Points) : Z ⟶ S :=
  Over.homMk (M.pairMap z w) (by
    change M.pairMap z w ≫ (p₁ ≫ M.t) ≫ a ≫ (geometricSpec E).hom = a ≫ (geometricSpec E).hom
    rw [← Category.assoc,pair_base,Category.id_comp])
def imagePoint (z : A.Points) := (D.model K).quotient (M.equiv compat z).val
theorem image_eq (z : A.Points) :
    M.sectionOf z ≫ M.quotientMap compat = a ≫ (show geometricSpec E ⟶ B.obj from M.imagePoint compat z).left := by
  apply D.h.hom_ext
  · have hf : M.quotientMap compat ≫ D.f = M.right ≫ D.π := D.h.lift_fst _ _ _
    rw [Category.assoc,hf,← Category.assoc]
    exact projectedQuotient_commutes B (specPointEquiv _ _ value) D.π D.t D.f D.h
      (Equiv.refl _) (M.equiv compat z).val
  · have ht : M.quotientMap compat ≫ B.obj.hom = M.t ≫ a ≫ (geometricSpec E).hom :=
      D.h.lift_snd _ _ _
    rw [Category.assoc,ht,← Category.assoc,section_base,Category.id_comp]
    exact ((Category.assoc _ _ _).trans
      (congrArg (fun f => a ≫ f) (Over.w (show geometricSpec E ⟶ B.obj from M.imagePoint compat z)))).symm
theorem restrict_pair (z w v : A.Points) (r : P ⟶ M.W) (hr : r ≫ M.t = p₁ ≫ M.t)
    (hv : M.pairMap z w ≫ r = M.sectionOf v) :
    B.restrict (M.pairPoint z w) (M.atPair compat r hr) =
      B.restrict (basePoint (E := E) (K := K)) (M.imagePoint compat v) := by
  apply Over.OverMorphism.ext
  change M.pairMap z w ≫ r ≫ M.quotientMap compat =
    a ≫ (show geometricSpec E ⟶ B.obj from M.imagePoint compat v).left
  rw [← Category.assoc,hv,image_eq]
theorem additive_points (h : M.Additive compat) (z w : A.Points) :
    (D.model K).quotient (M.equiv compat (z+w)).val =
      (D.model K).quotient (M.equiv compat z).val + (D.model K).quotient (M.equiv compat w).val := by
  have H := congrArg (B.restrict (M.pairPoint z w)) (show M.atPair compat M.sumMap M.sum_base =
    M.atPair compat p₁ rfl + M.atPair compat p₂ pullback.condition.symm from h)
  rw [map_add,M.restrict_pair compat z w (z+w) _ _ (M.pair_sum z w),
    M.restrict_pair compat z w z p₁ rfl (by rw [pairMap,pullback.lift_fst]),
    M.restrict_pair compat z w w p₂ _ (by rw [pairMap,pullback.lift_snd]),← map_add] at H
  apply (canonical_family_cut B (specPointEquiv _ _ value) D.t D.f D.h K).injective
  apply Subtype.ext
  exact congrArg (fun t : B.sections Z => (show Z ⟶ B.obj from t).left ≫ D.f) H
end
end Q473Plus.MarkedPullback
#print axioms Q473Plus.MarkedPullback.additive_points

open AlgebraicGeometry
open Q473Plus.Effect.KernelPoint Matrix CategoryTheory
open UniformBombieriLang.UniformPoints.PointBounds
open UniformBombieriLang.UniformBounds.GeneralPosition
open Set TopologicalSpace Matrix
namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
variable {g d : ℕ}

variable {p : ℕ} [Fact p.Prime]
local notation "QbarField" => AlgebraicClosure ℚ
local notation "QbaseField" => IntermediateField.adjoin ℚ (∅ : Set QbarField)
local notation "QmodelField" => (⊥ : IntermediateField QbaseField QbarField)


open Q473.DepthBridge

variable {K : Type} [Field K] [NumberField K] {m : ℕ} (A : AbelianVariety K)
local notation "V₃" => (Fin (2*m) → ZMod 3)
local notation "F₃" => Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3)
local notation "T₃" => sections A 3 1 (geometricSpec K)
local notation "L" => AlgebraicClosure K
variable {J : Type} (R : J → Type) [∀ i, CommRing (R i)] [∀ i, Algebra ℚ (R i)]
    (σ : ∀ i, Matrix.GeneralLinearGroup (Fin (2*m)) (ZMod 3) →* (R i ≃ₐ[ℚ] R i))
local notation "B₀" => (fun i => (invariantAlgebra (σ i) : Type))
def AdditiveChartSquares (P : ∀ i, (V₃ ≃+ T₃) → (F₃ → L) → (R i →ₐ[ℚ] L) → Prop)
    (family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field) : Prop :=
    ∀ (x : ClosedFramePoint B₀ d) (φ : x.field →ₐ[ℚ] K)
      (a : V₃ ≃+ T₃) (w : F₃ → L) (y : R x.chart →ₐ[ℚ] L),
      (∀ u, (∀ z, w (z*u) = w z) → u = 1) →
      P x.chart a w y →
      ∀ he : (IsScalarTower.toAlgHom ℚ K L).comp (φ.comp x.value) =
        y.comp (invariantAlgebra (σ x.chart)).val,
      let _ := φ.toRingHom.toAlgebra
      ∃ B : SchemeFamily (σ x.chart) x.value (family x),
        ∃ M : MarkedPullback B y A,
        M.Additive (fun r => DFunLike.congr_fun he r) ∧
        ∀ (u : F₃) (s : Gal K),
          (∀ t, a (u.val *ᵥ t) = (specAction s ≫
            (show geometricSpec K ⟶ torsionScheme A 3 1 from a t))) →
          (∀ t, w (t*u⁻¹) = (show L ≃ₐ[K] L from s) (w t)) →
          M.conjugate s ≫ M.right = M.right ≫ B.action.act u⁻¹

set_option maxHeartbeats 1800000 in
theorem AdditiveChartSquares.scheme
    (P : ∀ i, (V₃ ≃+ T₃) → (F₃ → L) → (R i →ₐ[ℚ] L) → Prop)
    (family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field)
    (fib : AdditiveChartSquares A R σ P family) : SchemeChartFibres A R σ P family := by
  apply MarkedChartSquares.scheme A R σ P family
  apply DescentChartSquares.marked A R σ P family
  intro x φ a w y free hy he
  let _ := φ.toRingHom.toAlgebra
  obtain ⟨B,M,add,transport⟩ := fib x φ a w y free hy he
  exact ⟨B,M,M.additive_points (fun r => DFunLike.congr_fun he r) add,transport⟩
end Q473Plus
#print axioms Q473Plus.AdditiveChartSquares.scheme
