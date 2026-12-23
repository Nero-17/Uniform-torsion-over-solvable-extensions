import s04_1021_cut_point_projection
import s04_1021_wide_root_inverse
import s04_1021_wide_four_sound

namespace Q473Plus.Effect.FiniteProof
open Project19 Atlas Atlas.Query
open Payload Leaf19 Degree SearchProgramRoot Extend19 Payload.GeometricFamily
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem firstChart1021 {K T : Type} [Field K] [Fintype T] [LinearOrder T]
    (G : GeometricFamily K) (b : Spec (CommRingCat.of K) ⟶ G.B)
    {m : ℕ} (s : Fin m ↪ G.points b) (U : T → G.X.Opens) (cov : iSup U = ⊤) :
    ∃ tag : Fin m → T,
      (∀ t, (s t).val (IsLocalRing.closedPoint K) ∈ U (tag t)) ∧
      (∀ t h, h < tag t → (s t).val (IsLocalRing.closedPoint K) ∉ U h) ∧
      (∑ h : T, Fintype.card {t // tag t = h}) = m ∧
      ∀ h : T, ∃ lift : {t // tag t = h} ↪ (G.openPiece (U h)).points b,
        ∀ t, chartPoint1021 G b (U h) (lift t) = s t.val := by
  classical
  have first (t : Fin m) :
      ∃ h, (s t).val (IsLocalRing.closedPoint K) ∈ U h ∧
        ∀ l, l < h → (s t).val (IsLocalRing.closedPoint K) ∉ U l := by
    let x := (s t).val (IsLocalRing.closedPoint K)
    let S := Finset.univ.filter fun h => x ∈ U h
    have hx : x ∈ iSup U := by rw [cov]; trivial
    obtain ⟨h, hh⟩ := Opens.mem_iSup.mp hx
    have ne : S.Nonempty := ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩⟩
    refine ⟨S.min' ne, (Finset.mem_filter.mp (S.min'_mem ne)).2, ?_⟩
    intro l hl hin
    exact (not_le_of_gt hl) (S.min'_le l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin⟩))
  choose tag mem early using first
  refine ⟨tag, mem, early, ?_, ?_⟩
  · simpa only [Fintype.card_sigma, Fintype.card_fin] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv tag)
  intro h
  have inside (t : {t // tag t = h}) :
      (s t.val).val (IsLocalRing.closedPoint K) ∈ U h := by
    exact Eq.mp (congrArg (fun k : T =>
      (s t.val).val (IsLocalRing.closedPoint K) ∈ U k) t.property) (mem t.val)
  choose v hv using fun t : {t // tag t = h} =>
    lift_open_field_point (U h) (s t.val).val (inside t)
  let l : {t // tag t = h} → (G.openPiece (U h)).points b := fun t =>
    ⟨v t, by
      change v t ≫ (U h).ι ≫ G.π = b
      rw [← Category.assoc, hv]
      exact (s t.val).property.1, by
      change (v t ≫ (U h).ι) (IsLocalRing.closedPoint K) ∈ G.total
      rw [hv]
      exact (s t.val).property.2⟩
  have hp (t) : chartPoint1021 G b (U h) (l t) = s t.val := Subtype.ext (hv t)
  refine ⟨⟨l, ?_⟩, hp⟩
  intro t w eq
  apply Subtype.ext
  apply s.injective
  rw [← hp t, ← hp w, eq]

variable {I : Type} [DecidableEq I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)] [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)] [Encodable I] [Fintype I]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))

theorem fixedRootOpenSample1021 (zero : cs 0 = scalarValue c)
    (i : I) (j : Fin D) {T : Type} [Fintype T] [LinearOrder T] (m : ℕ) :
    letI := wideDecidableEq J D
    letI := wideEncodable J D
    let verify := rootCheck (inputDispatch J E D (wideStart J))
      (wideRules J D (wideInsideCheck J D baseEquiv (pointEquiv J e) F cs f N z P rep)
        (branches19Check (Lift19.read21 J F cs f N e z P rep (D := D))))
    let L := (E i).map (decodeEquation c)
    let d := j.val + 1
    let G := cutFamily {p | p ∈ L} d
    let occ := nativeRootOccurs (fun k => (E k).map (decodeEquation c)) D
      (wideOccurs J (D := D) F cs f N)
    let root : ℕ ⊕ wideNode J D := .inl (label (i,j))
    ∀ (b : Spec (CommRingCat.of (F 0)) ⟶ G.B), G.valid b →
      ∀ (s : Fin m ↪ G.points b) (U : T → G.X.Opens), iSup U = ⊤ →
      (∀ x u t, verify x u t = true → ∀ n, occ x n → sampleCheck occ n u) ∧
      ∃ a : Fin d → F 0, b ≫ cutBase {p | p ∈ L} d = coefficientBase a ∧
        (∀ a' : Fin d → F 0, b ≫ cutBase {p | p ∈ L} d = coefficientBase a' → a = a') ∧
        ∃ enc : G.points b ↪ inverseRootPairs L d a,
          (∀ q : G.points b, q.val ≫ cutIncl {p | p ∈ L} d = evalPoint a (enc q).val.1) ∧
          (∃ whole : Fin m ↪ inverseRootPairs L d a, ∀ t, whole t = enc (s t)) ∧
          occ root m ∧ (∀ u t, verify root u t = true → sampleCheck occ m u) ∧
          ∃ tag : Fin m → T,
            (∀ t, (s t).val (IsLocalRing.closedPoint (F 0)) ∈ U (tag t)) ∧
            (∀ t h, h < tag t → (s t).val (IsLocalRing.closedPoint (F 0)) ∉ U h) ∧
            (∑ h : T, Fintype.card {t // tag t = h}) = m ∧
            ∀ h : T,
              let V := {t // tag t = h}
              ∃ lift : V ↪ (G.openPiece (U h)).points b,
                (∀ t, chartPoint1021 G b (U h) (lift t) = s t.val) ∧
                (∀ t, (lift t).val ≫ (U h).ι = (s t.val).val) ∧
                (∀ t, ((lift t).val ≫ (U h).ι) ≫ cutIncl {p | p ∈ L} d =
                  evalPoint a (enc (s t.val)).val.1) ∧
                (∃ part : Fin (Fintype.card V) ↪ inverseRootPairs L d a,
                  ∀ t, part (Fintype.equivFin V t) = enc (s t.val)) ∧
                occ root (Fintype.card V) ∧
                (∀ u t, verify root u t = true → sampleCheck occ (Fintype.card V) u) := by
  intro verify L d G occ root b hb s U cov
  letI := wideDecidableEq J D
  letI := wideEncodable J D
  have safe : ∀ x u t, verify x u t = true → ∀ n, occ x n → sampleCheck occ n u :=
    wideFourSound1021 F J E D c cs f N e z P rep zero
  obtain ⟨a, ha, uniq, enc, proj, chart, _⟩ := cut_projection1021 L d b hb
  have hit (n : ℕ) (w : Fin n ↪ inverseRootPairs L d a) : occ root n := by
    apply (nativeRootInverseIff (fun k => (E k).map (decodeEquation c)) D
      (wideOccurs J (D := D) F cs f N) (label (i,j)) n).mpr
    exact ⟨(i,j), read_label _, a, ⟨w⟩⟩
  have total := hit m (s.trans enc)
  obtain ⟨tag, mem, early, card, pieces⟩ := firstChart1021 G b s U cov
  refine ⟨safe, a, ha, uniq, enc, proj, ⟨s.trans enc, fun _ => rfl⟩, total,
    fun u t ok => safe root u t ok m total, tag, mem, early, card, ?_⟩
  intro h V
  obtain ⟨lift, hl⟩ := pieces h
  let part := (Fintype.equivFin V).symm.toEmbedding.trans
    ((lift.trans (chartPoint1021 G b (U h))).trans enc)
  have piece := hit (Fintype.card V) part
  refine ⟨lift, hl, fun t => congrArg Subtype.val (hl t), ?_, ⟨part, ?_⟩, piece,
    fun u t ok => safe root u t ok _ piece⟩
  · intro t
    exact (chart (U h) (lift t)).trans
      (congrArg (fun q => evalPoint a (enc q).val.1) (hl t))
  · intro t
    change enc (chartPoint1021 G b (U h)
      (lift ((Fintype.equivFin V).symm (Fintype.equivFin V t)))) = _
    rw [Equiv.symm_apply_apply, hl]

#print axioms firstChart1021
#print axioms fixedRootOpenSample1021
end Q473Plus.Effect.FiniteProof
