import s04_1240_2_hilbert_ops_torsion_points
import s04_1240_2_finite_etale_reduced
import s04_1240_2_kernel_pullback
import HilbertPointEquality

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Q473Plus.Effect.Payload

namespace Q473.LocalLaws1240.Torsion

variable {S A B : Scheme.{0}} {p : A ⟶ S} {r : B ⟶ S}
    (G : Ops p) (H : Ops r) (N : ℕ) (φ : A ⟶ B)

theorem fiber_polarization [IsReduced S] [IsSeparated r]
    [IsFinite (pullback.snd (m G N) G.e)] [Etale (pullback.snd (m G N) G.e)]
    (overBase : φ ≫ r = p)
    (polar : ∀ (L : Type) [Field L] [IsAlgClosed L] (b : Spec (.of L) ⟶ S),
      ∃ lam : Pt p b → Pt r b, lam (unitPt G b) = unitPt H b ∧
        ∀ x : Pt p b, x.val ≫ φ = (lam (timesPt G x (2*N))).val) :
    (pullback.fst (m G N) G.e ≫ φ = pullback.snd (m G N) G.e ≫ H.e) ∧
    ∀ {T : Scheme.{0}} (t : T ⟶ S) (x : T ⟶ A), x ≫ m G N = t ≫ G.e →
      x ≫ φ = t ≫ H.e := by
  let q := pullback.snd (m G N) G.e
  let a := pullback.fst (m G N) G.e
  haveI : IsReduced (pullback (m G N) G.e) := finite_etale_reduced_1240 q
  have ha : a ≫ p = q := by
    let y : fiber G N q := ⟨𝟙 _, Category.id_comp _⟩
    have h : (𝟙 _ ≫ a) ≫ p = q := (projectPt G N y).property
    rwa [Category.id_comp] at h
  have hz : a ≫ φ = q ≫ H.e := by
    apply hilbertPointEquality r
    · rw [Category.assoc, overBase, ha, Category.assoc, H.he, Category.comp_id]
    · intro L _ _ u
      let b := u ≫ q
      let y : fiber G N b := ⟨u, rfl⟩
      let z := projectKilled G N y
      obtain ⟨lam, h0, hφ⟩ := polar L b
      rw [← Category.assoc, ← Category.assoc]
      change z.val.val ≫ φ = b ≫ H.e
      rw [hφ z.val, z.property, h0]
      rfl
  refine ⟨hz, ?_⟩
  intro T t x hx
  exact (Q473.Kernel1240.factor_and_vanish (m G N) G.e H.e φ hz t x hx).2

end Q473.LocalLaws1240.Torsion
