import Q473Plus.MarkedSquareImages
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
noncomputable def sectionOf (z : A.Points) : Ω ⟶ M.W :=
  ((sectionPB M.left M.t _ _ M.sourceSquare).symm (pointSection A z)).val
theorem section_left (z : A.Points) : M.sectionOf z ≫ M.left = (pointSection A z).val :=
  congrArg Subtype.val ((sectionPB M.left M.t _ _ M.sourceSquare).apply_symm_apply (pointSection A z))
theorem section_base (z : A.Points) : M.sectionOf z ≫ M.t = 𝟙 _ :=
  ((sectionPB M.left M.t _ _ M.sourceSquare).symm (pointSection A z)).property
include compat in
theorem section_right (z : A.Points) :
    (M.equiv compat z).val.val = M.sectionOf z ≫ M.right := rfl
include compat in
theorem naturality [Finite G] (g : G) (s : Field.absoluteGaloisGroup K)
    (δ : M.W ⟶ M.W) (hl : δ ≫ M.left = M.left)
    (ht : δ ≫ M.t = M.t ≫ Spec.map (CommRingCat.ofHom s.toRingEquiv.toRingHom))
    (hr : δ ≫ M.right = M.right ≫ D.action.act g) (z : A.Points) :
    let _ := (D.model K).upper
    let _ := (D.model K).galois
    g • (M.equiv compat (s • z)).val = s • (M.equiv compat z).val := by
  have he : M.sectionOf (s • z) ≫ δ =
      Spec.map (CommRingCat.ofHom s.toRingEquiv.toRingHom) ≫ M.sectionOf z := by
    apply M.sourceSquare.hom_ext
    · rw [Category.assoc,hl,section_left,Category.assoc,section_left]
      rfl
    · rw [Category.assoc,ht,← Category.assoc,section_base,Category.id_comp,
        Category.assoc,section_base,Category.comp_id]
  apply Subtype.ext
  change (M.sectionOf (s • z) ≫ M.right) ≫ D.action.act g =
    Spec.map (CommRingCat.ofHom s.toRingEquiv.toRingHom) ≫ M.sectionOf z ≫ M.right
  rw [Category.assoc,← hr,← Category.assoc,he,Category.assoc]
noncomputable def conjugate (s : Field.absoluteGaloisGroup K) : M.W ⟶ M.W :=
  M.sourceSquare.lift M.left (M.t ≫ Spec.map (CommRingCat.ofHom s.toRingEquiv.toRingHom)) (by
    rw [M.sourceSquare.w, Category.assoc, ← Spec.map_comp]
    exact congrArg (fun f => M.t ≫ Spec.map f)
      (CommRingCat.hom_ext (RingHom.ext fun x => (s.commutes x).symm)))
theorem conjugate_unique (s : Field.absoluteGaloisGroup K) (δ : M.W ⟶ M.W)
    (hl : δ ≫ M.left = M.left)
    (ht : δ ≫ M.t = M.t ≫ Spec.map (CommRingCat.ofHom s.toRingEquiv.toRingHom)) :
    δ = M.conjugate s := by
  apply M.sourceSquare.hom_ext
  · exact hl.trans (M.sourceSquare.lift_fst _ _ _).symm
  · exact ht.trans (M.sourceSquare.lift_snd _ _ _).symm
include compat in
theorem descent [Finite G] (g : G) (s : Field.absoluteGaloisGroup K)
    (hr : M.conjugate s ≫ M.right = M.right ≫ D.action.act g) (z : A.Points) :
    let _ := (D.model K).upper
    let _ := (D.model K).galois
    g • (M.equiv compat (s • z)).val = s • (M.equiv compat z).val :=
  M.naturality compat g s (M.conjugate s) (M.sourceSquare.lift_fst _ _ _)
    (M.sourceSquare.lift_snd _ _ _) hr z
end Q473Plus.MarkedPullback
#print axioms Q473Plus.MarkedPullback.descent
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
def DescentChartSquares (P : ∀ i, (V₃ ≃+ T₃) → (F₃ → L) → (R i →ₐ[ℚ] L) → Prop)
    (family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field) : Prop :=
    ∀ (x : ClosedFramePoint B₀ d) (φ : x.field →ₐ[ℚ] K)
      (a : V₃ ≃+ T₃) (w : F₃ → L) (y : R x.chart →ₐ[ℚ] L),
      (∀ u, (∀ z, w (z*u) = w z) → u = 1) →
      P x.chart a w y →
      ∀ he : (IsScalarTower.toAlgHom ℚ K L).comp (φ.comp x.value) =
        y.comp (invariantAlgebra (σ x.chart)).val,
      let _ := φ.toRingHom.toAlgebra
      ∃ B : SchemeFamily (σ x.chart) x.value (family x),
        let D := B.model K
        let X := D.Upper
        letI := D.upper
        letI := D.galois
        let q := D.quotient
        ∃ M : MarkedPullback B y A,
        let e := M.equiv (fun r => DFunLike.congr_fun he r)
        let f := fun z => (e z).val
        (∀ z t, q (f (z+t)) = q (f z) + q (f t)) ∧
        ∀ (u : F₃) (s : Gal K),
          (∀ t, a (u.val *ᵥ t) = (specAction s ≫
            (show geometricSpec K ⟶ torsionScheme A 3 1 from a t))) →
          (∀ t, w (t*u⁻¹) = (show L ≃ₐ[K] L from s) (w t)) →
          M.conjugate s ≫ M.right = M.right ≫ B.action.act u⁻¹

set_option maxHeartbeats 1800000 in
theorem DescentChartSquares.marked
    (P : ∀ i, (V₃ ≃+ T₃) → (F₃ → L) → (R i →ₐ[ℚ] L) → Prop)
    (family : ∀ x : ClosedFramePoint B₀ d, AbelianVariety x.field)
    (fib : DescentChartSquares A R σ P family) : MarkedChartSquares A R σ P family := by
  intro x φ a w y free hy he
  let _ := φ.toRingHom.toAlgebra
  obtain ⟨B,M,add,transport⟩ := fib x φ a w y free hy he
  refine ⟨B,M,add,?_⟩
  intro u s ha hw z
  exact M.descent (fun r => DFunLike.congr_fun he r) u⁻¹ s (transport u s ha hw) z
end Q473Plus
#print axioms Q473Plus.DescentChartSquares.marked
