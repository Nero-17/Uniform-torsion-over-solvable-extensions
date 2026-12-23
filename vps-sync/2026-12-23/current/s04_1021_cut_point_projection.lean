import s04_1021_wide_root_inverse
import SearchRootCoordinates
import Q473Plus.Effect.OpenPiece
namespace Q473Plus.Effect.Degree
open CategoryTheory AlgebraicGeometry MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem projected_coordinates1021 {K J : Type} [Field K]
    (E : Set (MvPolynomial J K)) (d : ℕ)
    (b : Spec (CommRingCat.of K) ⟶ (coefficientFamily E d).B)
    (hb : (coefficientFamily E d).valid b) :
    ∃ a : Fin d → K, b = coefficientBase a ∧
      ∃ f : (coefficientFamily E d).points b ↪ coefficientFibre E d a,
        ∀ q : (coefficientFamily E d).points b, q.val = evalPoint a (f q).val := by
  classical
  let B := MvPolynomial (Fin d) K
  let S := MvPolynomial (Fin d ⊕ J × Fin d) K
  let u : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of B) := b
  let ψ : B →+* K := (Spec.preimage u).hom
  let a := fun i => ψ (X i)
  have base (x : K) : ψ (C x) = x := by
    have e := hb.1
    change u ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)) = 𝟙 _ at e
    rw [← Spec.map_preimage u,← Spec.map_comp,← Spec.map_id] at e
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective e)) x
  have coord (q : (coefficientFamily E d).points b) :
      ∃ z : coefficientFibre E d a, q.val = evalPoint a z.val := by
    let p : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of S) := q.val
    let φ : S →+* K := (Spec.preimage p).hom
    let z := fun i : J × Fin d => φ (X (Sum.inr i))
    have comp (x : B) : φ (rename Sum.inl x) = ψ x := by
      have square := q.property.1
      change p ≫ Spec.map (CommRingCat.ofHom
        (rename (R := K) (Sum.inl : Fin d → Fin d ⊕ J × Fin d)).toRingHom) = u at square
      rw [← Spec.map_preimage p, ← Spec.map_preimage u, ← Spec.map_comp] at square
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective square)) x
    have ev : φ = (aeval (R := K) (Sum.elim a z)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro x
        have e := comp (C x)
        rw [rename_C,base] at e
        simpa using e
      · rintro (i|i)
        · simpa [a] using comp (X i)
        · simp [z] <;> rfl
    have eq : p = evalPoint a z := by
      rw [← Spec.map_preimage p]
      exact congrArg Spec.map (CommRingCat.hom_ext ev)
    have mem := q.property.2
    change p (IsLocalRing.closedPoint K) ∈ (coefficientFamily E d).total at mem
    rw [eq] at mem
    exact ⟨⟨z,fun h => mem.1 ((mem_evalPoint_iff a z _).mpr h),
      fun F h i => (mem_evalPoint_iff a z _).mp (mem.2 F h i)⟩,eq⟩
  choose f hf using coord
  have evBase : ψ = (aeval (R := K) a).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simpa using base x
    · intro i
      simp [a] <;> rfl
  have he : u = coefficientBase a := by
    rw [← Spec.map_preimage u]
    exact congrArg Spec.map (CommRingCat.hom_ext evBase)
  refine ⟨a, he, ⟨f, ?_⟩, hf⟩
  intro q r e
  apply Subtype.ext
  rw [hf q,hf r,e]

theorem base_unique1021 {K : Type} [Field K] {d : ℕ} {a c : Fin d → K}
    (h : coefficientBase a = coefficientBase c) : a = c := by
  unfold coefficientBase at h
  funext i
  have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) (X i)
  change aeval (R := K) a (X i) = aeval (R := K) c (X i) at e
  simpa using e

open Payload Payload.GeometricFamily
noncomputable def chartPoint1021 {K : Type} [Field K] (F : GeometricFamily K)
    (b : Spec (CommRingCat.of K) ⟶ F.B) (U : F.X.Opens) :
    (F.openPiece U).points b ↪ F.points b where
  toFun x := ⟨x.val ≫ U.ι, (Category.assoc
    (show Spec (CommRingCat.of K) ⟶ U.toScheme from x.val) U.ι F.π).trans x.property.1,
    x.property.2⟩
  inj' := by
    intro x y h
    exact Subtype.ext ((cancel_mono U.ι).mp (congrArg Subtype.val h))

open Q473Plus.Effect.FiniteProof

theorem cut_projection1021 {K J : Type} [Field K]
    (L : List (MvPolynomial J K)) (d : ℕ)
    (b : Spec (CommRingCat.of K) ⟶ (cutFamily {p | p ∈ L} d).B)
    (hb : (cutFamily {p | p ∈ L} d).valid b) :
    let E : Set (MvPolynomial J K) := {p | p ∈ L}
    let F := cutFamily E d
    ∃ a : Fin d → K, b ≫ cutBase E d = coefficientBase a ∧
      (∀ c : Fin d → K, b ≫ cutBase E d = coefficientBase c → a = c) ∧
      ∃ e : F.points b ↪ inverseRootPairs L d a,
        (∀ q : F.points b, q.val ≫ cutIncl E d = evalPoint a (e q).val.1) ∧
        (∀ (U : F.X.Opens) (x : (F.openPiece U).points b),
          (x.val ≫ U.ι) ≫ cutIncl E d =
            evalPoint a (e (chartPoint1021 F b U x)).val.1) ∧
        (∀ (U V : F.X.Opens) (x : (F.openPiece U).points b) (y : (F.openPiece V).points b),
          e (chartPoint1021 F b U x) = e (chartPoint1021 F b V y) ↔
            x.val ≫ U.ι = y.val ≫ V.ι) := by
  intro E F
  have valid : (coefficientFamily E d).valid (b ≫ cutBase E d) := by
    refine ⟨?_, Set.mem_univ _⟩
    rw [Category.assoc]
    exact hb.1
  obtain ⟨a, ha, f, hf⟩ := projected_coordinates1021 E d _ valid
  let i : F.points b ↪ (coefficientFamily E d).points (b ≫ cutBase E d) :=
    { toFun := fun x => ⟨x.val ≫ cutIncl E d, by
        rw [Category.assoc, cut_square, ← Category.assoc, x.property.1],
        cut_mem E d (x.val (IsLocalRing.closedPoint K))⟩
      inj' := by
        intro x y h
        exact Subtype.ext ((cancel_mono (cutIncl E d)).mp (congrArg Subtype.val h)) }
  let e := (i.trans f).trans (inverseRootEquiv L d a).toEmbedding
  have proj (q : F.points b) : q.val ≫ cutIncl E d = evalPoint a (e q).val.1 := by
    change (i q).val = evalPoint a (inverseRootEquiv L d a (f (i q))).val.1
    rw [inverseRootEquiv_fst]
    exact hf (i q)
  refine ⟨a, ha, fun c hc => base_unique1021 (ha.symm.trans hc), e, proj,
    fun U x => proj (chartPoint1021 F b U x), ?_⟩
  intro U V x y
  constructor
  · intro h
    exact congrArg Subtype.val (e.injective h)
  · intro h
    exact congrArg e (Subtype.ext h)

#print axioms cut_projection1021
end Q473Plus.Effect.Degree
