import s04_1240_2_hilbert_faithfully_flat
import s04_1240_2_hilbert_kernel_translation
import s04_1240_2_hilbert_translation_equalizes

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q473.LocalLaws1240.Translation
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096

variable {K : Type} [Field K] {A B S : Scheme.{0}} {p : A ⟶ S} {r : B ⟶ S}

private theorem cancel_pair (q : Over.mk p ⟶ Over.mk p)
    [Epi (prod.map q q)] (a b : pullback p p ⟶ B)
    (ha : a ≫ r = pullback.fst p p ≫ p) (hb : b ≫ r = pullback.fst p p ≫ p)
    (h : pairMap q.left (Over.w q) ≫ a = pairMap q.left (Over.w q) ≫ b) :
    a = b := by
  let X := Over.mk p
  let e := Over.prodLeftIsoPullback X X
  have ef : e.hom ≫ pullback.fst p p = (prod.fst : X ⨯ X ⟶ X).left :=
    Over.prodLeftIsoPullback_hom_fst X X
  have es : e.hom ≫ pullback.snd p p = (prod.snd : X ⨯ X ⟶ X).left :=
    Over.prodLeftIsoPullback_hom_snd X X
  have hf : e.hom ≫ (pullback.fst p p ≫ p) = (X ⨯ X).hom := by
    rw [← Category.assoc, ef]
    exact Over.w (prod.fst : X ⨯ X ⟶ X)
  let u : X ⨯ X ⟶ Over.mk r := Over.homMk (e.hom ≫ a)
    (by
      change (e.hom ≫ a) ≫ r = (X ⨯ X).hom
      rw [Category.assoc, ha]
      exact hf)
  let v : X ⨯ X ⟶ Over.mk r := Over.homMk (e.hom ≫ b)
    (by
      change (e.hom ≫ b) ≫ r = (X ⨯ X).hom
      rw [Category.assoc, hb]
      exact hf)
  have comm : (prod.map q q).left ≫ e.hom = e.hom ≫ pairMap q.left (Over.w q) := by
    apply pullback.hom_ext
    · change ((prod.map q q).left ≫ e.hom) ≫ pullback.fst p p =
        (e.hom ≫ pairMap (p := p) (q := p) q.left (Over.w q)) ≫ pullback.fst p p
      rw [Category.assoc, Category.assoc, ef, pairMap, pullback.lift_fst,
        ← Category.assoc e.hom, ef]
      exact congrArg (fun t : X ⨯ X ⟶ X => t.left) (prod.map_fst q q)
    · change ((prod.map q q).left ≫ e.hom) ≫ pullback.snd p p =
        (e.hom ≫ pairMap (p := p) (q := p) q.left (Over.w q)) ≫ pullback.snd p p
      rw [Category.assoc, Category.assoc, es, pairMap, pullback.lift_snd,
        ← Category.assoc e.hom, es]
      exact congrArg (fun t : X ⨯ X ⟶ X => t.left) (prod.map_snd q q)
  have huv : u = v := by
    apply (cancel_epi (prod.map q q)).mp
    apply Over.OverMorphism.ext
    change (prod.map q q).left ≫ e.hom ≫ a = (prod.map q q).left ≫ e.hom ≫ b
    rw [← Category.assoc, ← Category.assoc, comm, Category.assoc, Category.assoc, h]
  apply (cancel_epi e.hom).mp
  exact congrArg (fun t : X ⨯ X ⟶ Over.mk r => t.left) huv

open Torsion

private theorem m_add (G : Ops p) (N : ℕ)
    (laws : ∀ (T : Scheme.{0}) (t : T ⟶ S), Laws G t)
    (hm : m G N ≫ p = p) :
    G.M ≫ m G N = pairMap (m G N) hm ≫ G.M := by
  let t := pullback.fst p p ≫ p
  let x : Pt p t := ⟨pullback.fst p p, rfl⟩
  let y : Pt p t := ⟨pullback.snd p p, pullback.condition.symm⟩
  have hxy : pullback.lift x.val y.val (x.property.trans y.property.symm) =
      𝟙 (pullback p p) := by
    apply pullback.hom_ext <;> simp [x, y]
  have hv : (mul G x y).val = G.M := by
    change pullback.lift x.val y.val _ ≫ G.M = G.M
    rw [hxy, Category.id_comp]
  let a := times G (2*N) x
  let b := times G (2*N) y
  have hl : pullback.lift a.val b.val (a.property.trans b.property.symm) =
      pairMap (m G N) hm := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, pairMap, pullback.lift_fst]
      exact (evalM G (2*N) x).symm
    · rw [pullback.lift_snd, pairMap, pullback.lift_snd]
      exact (evalM G (2*N) y).symm
  calc
    G.M ≫ m G N = (mul G x y).val ≫ m G N := by rw [hv]
    _ = (times G (2*N) (mul G x y)).val := evalM G (2*N) _
    _ = (mul G a b).val := congrArg Subtype.val (additive G (laws _ t) x y (2*N))
    _ = _ := congrArg (fun f => f ≫ G.M) hl

theorem hilbert_factor_additive (π : S ⟶ Spec (CommRingCat.of K)) [Smooth π]
    [IsProper p] [Smooth p] [GeometricallyConnected p]
    (G : Ops p) (H : Ops r) (N : ℕ)
    (laws : ∀ (T : Scheme.{0}) (t : T ⟶ S), Laws G t)
    [IsFinite (pullback.snd (m G N) G.e)] [Etale (pullback.snd (m G N) G.e)]
    (φ ψ : A ⟶ B) (hφ : φ ≫ r = p) (hψ : ψ ≫ r = p)
    (fac : m G N ≫ ψ = φ) (hadd : G.M ≫ φ = pairMap φ hφ ≫ H.M) :
    G.M ≫ ψ = pairMap ψ hψ ≫ H.M := by
  let q := overMultiplication G N
  haveI : Epi (prod.map q q) :=
    (hilbert_faithfully_flat π G N laws).2.2.2.2.2
  have hm : m G N ≫ p = p := Over.w q
  have hc : pairMap (m G N) hm ≫ pairMap ψ hψ = pairMap φ hφ := by
    apply pullback.hom_ext
    · simp only [pairMap, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, fac]
    · simp only [pairMap, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, fac]
  apply cancel_pair (r := r) q
  · rw [Category.assoc, hψ, G.hM]
  · rw [Category.assoc, H.hM, pairMap, pullback.lift_fst_assoc, Category.assoc, hψ]
  · change pairMap (m G N) hm ≫ G.M ≫ ψ =
      pairMap (m G N) hm ≫ pairMap ψ hψ ≫ H.M
    rw [← Category.assoc, ← m_add G N laws hm, Category.assoc, fac, hadd,
      ← Category.assoc (pairMap (m G N) hm), hc]

end
end Q473.LocalLaws1240.Translation
