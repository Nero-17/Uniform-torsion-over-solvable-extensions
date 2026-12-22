import Q473Plus.Effect.Compatible
namespace Q473Plus.Effect.Payload.Transitions
open CategoryTheory AlgebraicGeometry Opposite
noncomputable section
variable {X : Scheme.{0}} {J : Type} {U : J → X.Opens} (a : Transitions U)
  {V W Z : X.Opens}

open Classical in
def restrict (g : W ≤ V) : a.compatible V →ₛₗ[(X.presheaf.map (homOfLE g).op).hom] a.compatible W :=
  if h : Nonempty (Ind U V) then
    let i := h.some
    (a.coordIso W (down g i)).symm.toLinearMap.comp
      (((X.presheaf.map (homOfLE g).op).hom.toSemilinearMap).comp
        (a.coordIso V i).toLinearMap)
  else 0

theorem restrict_apply (g : W ≤ V) (s : a.compatible V) (i : Ind U V) :
    (a.restrict g s).1 (down g i) = X.presheaf.map (homOfLE g).op (s.1 i) := by
  have h : Nonempty (Ind U V) := ⟨i⟩
  unfold restrict
  rw [dif_pos h]
  change X.presheaf.map (homOfLE g).op (s.1 h.some) * a.entry (down g h.some) (down g i) = _
  rw [← entry_res,← map_mul,s.2 h.some i]

theorem restrict_ext (g : W ≤ V) (s : a.compatible V) (i : Ind U V) :
    a.coordIso W (down g i) (a.restrict g s) =
      X.presheaf.map (homOfLE g).op (a.coordIso V i s) := a.restrict_apply g s i

theorem restrict_self (s : a.compatible V) : a.restrict le_rfl s = s := by
  apply Subtype.ext
  funext i
  exact (a.restrict_apply le_rfl s i).trans (ConcreteCategory.congr_hom (X.presheaf.map_id _) _)

theorem restrict_comp (g : W ≤ V) (k : Z ≤ W) (s : a.compatible V) :
    a.restrict (k.trans g) s = a.restrict k (a.restrict g s) := by
  by_cases h : Nonempty (Ind U V)
  · obtain ⟨i⟩ := h
    apply (a.coordIso Z (down (k.trans g) i)).injective
    rw [restrict_ext]
    change _ = a.coordIso Z (down k (down g i)) _
    rw [restrict_ext,restrict_ext,← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  · have e : s = 0 := Subtype.ext (funext fun i => (h ⟨i⟩).elim)
    rw [e,map_zero,map_zero,map_zero]
end
end Q473Plus.Effect.Payload.Transitions
