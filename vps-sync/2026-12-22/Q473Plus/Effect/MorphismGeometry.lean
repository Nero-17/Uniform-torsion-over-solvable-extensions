import Q473Plus.Effect.SchemeGeometry
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
open AlgebraicGeometry
open scoped CategoryTheory
namespace Q473Plus.Effect.RankTables.StandardChart
open Q473Plus.Effect.Atlas Q473Plus.Effect.Atlas.Query MvPolynomial
variable {m : ℕ} (S : StandardChart m)
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (c : ℕ → k)
variable (M : S.Model (Ω := Ω) c)
    (X : Ideal (MvPolynomial (Fin 1 × Fin (embeddingRank m)) Ω) → Scheme.{0})

def MorphismGeometry : Prop :=
  ∀ P Q, M.good P Q →
    (∀ a b d : Fin (embeddingRank m) → Ω, normalized a → normalized b → normalized d →
      groupRel S.matrix.idx Q a b d → a ∈ groupCone P ∧ b ∈ groupCone P ∧ d ∈ groupCone P) →
    ∀ [_A : AddCommGroup (groupCone P)],
    (∀ a b d : groupCone P, groupRel S.matrix.idx Q a.val b.val d.val ↔ a + b = d) →
    ∃ (f : X P ⟶ Spec (CommRingCat.of Ω)) (_ : LocallyOfFiniteType f) (_ : CompactSpace (X P)) 
      (point : groupCone P ≃ {p : Spec (CommRingCat.of Ω) ⟶ X P // p ≫ f = 𝟙 _})
      (translate : groupCone P → (X P ⟶ X P))
      (H : ConnectedComponents (X P) → Polynomial ℚ) (degree : ConnectedComponents (X P) → ℕ),
      translate 0 = 𝟙 _ ∧ (∀ a b, translate a ≫ translate b = translate (a+b)) ∧
      (∀ a b, (point b).val ≫ translate a = (point (a+b)).val) ∧
      (∀ i, 0 < degree i) ∧
      (∀ [ftc : Fintype (ConnectedComponents (X P))], ∑ i, H i = Polynomial.C (embeddingRank m : ℚ) * Polynomial.X^(4*m)) ∧
      (∀ i, (degree i : ℚ) = ((4*m).factorial : ℚ) * (H i).coeff (4*m)) ∧
      (ConnectedSpace (X P) → ∀ n : ℕ, 0 < n → Function.Surjective fun a : groupCone P => n • a)





theorem morphism_geometry (h : S.MorphismGeometry c M X) :
    S.SchemeGeometry c M X := by
  intro P Q good closed inst law
  obtain ⟨f,ft,compact,point,translate,H,degree,unit,act,action,pos,total,lead,divisible⟩ :=
    h P Q good closed law
  letI := ft
  let z : ↥(Spec (CommRingCat.of Ω)) := IsLocalRing.closedPoint Ω
  refine ⟨f,ft,compact,fun a => (point a).val z,H,degree,?_,?_,pos,total,lead,divisible⟩
  · intro a
    let t : X P ≅ X P :=
      { hom := translate a
        inv := translate (-a)
        hom_inv_id := by rw [act,add_neg_cancel,unit]
        inv_hom_id := by rw [act,neg_add_cancel,unit] }
    refine ⟨t,fun b => ?_⟩
    exact congrArg (fun g : Spec (CommRingCat.of Ω) ⟶ X P => g z) (action a b)
  · intro x hx
    obtain ⟨a,ha⟩ := point.surjective ⟨pointOfClosedPoint f x hx,pointOfClosedPoint_comp f x hx⟩
    exact ⟨a,by change (point a).val z = x; rw [ha]; exact pointOfClosedPoint_apply f x hx z⟩
end Q473Plus.Effect.RankTables.StandardChart
