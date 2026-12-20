import HilbertLocal
import Mathlib.Data.Fintype.BigOperators

namespace Q473Plus.Effect.Payload
open CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] {X : Scheme.{0}} (U : X.OpenCover.{0})
    (p : X ⟶ Spec (.of K)) (L : Type) [Field L] [Algebra K L]

theorem hilbert_chart_surjective : Function.Surjective (chartImage U p (L := L)) := by
  intro x
  obtain ⟨i,y,hy⟩ := hilbert_lift_field_point U x.val
  have base : y ≫ U.f i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap K L)) := by
    rw [← Category.assoc,hy,x.property]
  exact ⟨⟨i,y,base⟩,Subtype.ext hy⟩

variable {C : U.I₀ → Type} (valid : ∀ i, C i → Prop)
    (coord : ∀ i, markedPoints (U.f i ≫ p) L → C i)
    (inj : ∀ i, Function.Injective (coord i))
    (sound : ∀ i x, valid i (coord i x))

noncomputable def hilbertCoordinateLift
    (coord : ∀ i, markedPoints (U.f i ≫ p) L → C i)
    (inj : ∀ i, Function.Injective (coord i))
    (sound : ∀ i x, valid i (coord i x)) :
    markedPoints p L ↪ Σ i : U.I₀, {z : C i // valid i z} := by
  let pick := Function.surjInv (hilbert_chart_surjective U p L)
  let enc : hilbertChartPoints U p L → Σ i : U.I₀, {z : C i // valid i z} :=
    fun x => ⟨x.1, coord x.1 x.2, sound x.1 x.2⟩
  have hi : Function.Injective enc := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have ij : i = j := congrArg Sigma.fst h
    subst j
    have e : (⟨coord i x, sound i x⟩ : {z : C i // valid i z}) =
        ⟨coord i y, sound i y⟩ := eq_of_heq (Sigma.mk.inj h).2
    have xy := inj i (congrArg Subtype.val e)
    rw [xy]
  exact ⟨enc ∘ pick, hi.comp (Function.rightInverse_surjInv
    (hilbert_chart_surjective U p L)).injective⟩

include inj sound in
theorem hilbert_coordinate_bound [Fintype U.I₀]
    (bound : U.I₀ → ℕ)
    (count : ∀ i, Finite {z : C i // valid i z} ∧ Nat.card {z : C i // valid i z} ≤ bound i) :
    Finite (markedPoints p L) ∧ Nat.card (markedPoints p L) ≤ ∑ i, bound i := by
  classical
  letI : ∀ i, Finite {z : C i // valid i z} := fun i => (count i).1
  letI : ∀ i, Fintype {z : C i // valid i z} := fun i => Fintype.ofFinite _
  let emb := hilbertCoordinateLift U p L valid coord inj sound
  letI : Finite (markedPoints p L) := Finite.of_injective emb emb.injective
  refine ⟨inferInstance, (Nat.card_le_card_of_injective emb emb.injective).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_le_sum fun i _ => by simpa only [Nat.card_eq_fintype_card] using (count i).2

end Q473Plus.Effect.Payload
