import Q473Plus.Effect.AtlasPacket
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
namespace Q473Plus.Effect.Payload
open AlgebraicGeometry CategoryTheory
noncomputable section

def crossing {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (z : ι → R),
    Function.Injective z ∧ IsLocalRing.maximalIdeal R = Ideal.span (Set.range z) ∧
    ringKrullDim R = (Nat.card ι : WithBot ℕ∞) ∧
    ∃ (n : ℕ) (i : Fin n → ι), Function.Injective i ∧ I = Ideal.span {∏ j, z (i j)}

theorem empty_crossing (R : Type) [CommRing R] [IsRegularLocalRing R] :
    crossing (⊤ : Ideal R) := by
  have fg : (IsLocalRing.maximalIdeal R).FG := isNoetherian_def.mp inferInstance _
  obtain ⟨s,hcard,hs⟩ := Submodule.FG.exists_span_finset_card_eq_spanFinrank fg
  refine ⟨↥s,inferInstance,Subtype.val,Subtype.val_injective,?_,?_,0,Fin.elim0,?_,?_⟩
  · rw [Subtype.range_coe]
    exact hs.symm
  · rw [Nat.card_eq_fintype_card,Fintype.card_coe,hcard]
    exact (IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).symm
  · exact fun a => Fin.elim0 a
  · simp

variable {X : Scheme.{0}}
def idealStalk (D : X.IdealSheafData) (x : X) : Ideal (X.presheaf.stalk x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), (D.ideal U).map (X.presheaf.germ U x hx).hom

theorem empty_stalk (x : X) (U : X.affineOpens) (hx : x ∈ U.1) :
    idealStalk ⊤ x = ⊤ := by
  apply top_unique
  unfold idealStalk
  apply le_iSup_of_le U
  apply le_iSup_of_le hx
  change ⊤ ≤ Ideal.map _ ⊤
  rw [Ideal.map_top]

theorem empty_nc (reg : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) (x : X) :
    ∃ (U : Scheme.{0}) (p : U ⟶ X), Etale p ∧
      ∃ y, p y = x ∧ crossing (idealStalk ((⊤ : X.IdealSheafData).comap p) y) := by
  obtain ⟨V,hV,hx,_⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
  refine ⟨X,𝟙 X,inferInstance,x,rfl,?_⟩
  rw [Scheme.IdealSheafData.comap_top,empty_stalk x ⟨V,hV⟩ hx]
  letI := reg x
  exact empty_crossing _
end
end Q473Plus.Effect.Payload
