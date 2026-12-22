import Q473Plus.TransportExtension
import Q473Plus.SchemeImages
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

set_option maxHeartbeats 1600000 in
theorem marking_transport {X : Type} [MulAction F₃ X] [MulAction (Gal K) X]
    (a : V₃ ≃+ T₃) (w : F₃ → L) (f : A.Points → X)
    (compat : ∀ (u : F₃) (s : Gal K),
      (∀ t, a (u.val *ᵥ t) = (specAction s ≫
        (show geometricSpec K ⟶ torsionScheme A 3 1 from a t))) →
      (∀ t, w (t*u⁻¹) = (show L ≃ₐ[K] L from s) (w t)) →
      ∀ z, u⁻¹ • f (s • z) = s • f z) :
    ∃ F : (V₃ → T₃) → (F₃ → L) → A.Points → X, F a w = f ∧
      (∀ (u : F₃) z, F (fun t => a (u.val *ᵥ t)) (fun t => w (t*u⁻¹)) z = u⁻¹ • f z) ∧
      ∀ (s : Gal K) z, F (fun t => specAction s ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from a t))
        (fun t => (show L ≃ₐ[K] L from s) (w t)) (s • z) = s • f z := by
  let shift : F₃ → (V₃ → T₃) × (F₃ → L) :=
    fun u => (fun t => a (u.val *ᵥ t),fun t => w (t*u⁻¹))
  let conj : Gal K → (V₃ → T₃) × (F₃ → L) := fun s =>
    (fun t => specAction s ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from a t),
      fun t => (show L ≃ₐ[K] L from s) (w t))
  have one : shift 1 = (⇑a,w) := by simp [shift]
  have inj : Function.Injective shift := by
    intro u v e
    exact Units.ext (Matrix.ext_of_mulVec_single fun i =>
      a.injective (congrFun (congrArg Prod.fst e) _))
  have same (s t : Gal K) (e : conj s = conj t) : shift 1 = conj (t⁻¹ * s) := by
    rw [one]
    apply Prod.ext
    · funext z
      change (show geometricSpec K ⟶ torsionScheme A 3 1 from a z) = specAction (t⁻¹ * s) ≫ _
      have he : specAction s ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from a z) =
          specAction t ≫ (show geometricSpec K ⟶ torsionScheme A 3 1 from a z) :=
        congrFun (congrArg Prod.fst e) z
      erw [specAction_mul,Category.assoc,he,← Category.assoc,← specAction_mul,
        inv_mul_cancel,specAction_one,Category.id_comp]
    · funext z
      let S : L ≃ₐ[K] L := s
      let T : L ≃ₐ[K] L := t
      have he : S (w z) = T (w z) := congrFun (congrArg Prod.snd e) z
      change w z = T.symm (S (w z))
      rw [he,T.symm_apply_apply]
  obtain ⟨F,hF,hs,hc⟩ := transport_extension shift conj f inj same
    (fun u s e => compat u s (congrFun (congrArg Prod.fst e)) (congrFun (congrArg Prod.snd e)))
  rw [one] at hF
  exact ⟨fun b v => F (b,v),funext hF,hs,hc⟩
end Q473Plus
