import s04_1021_first_inverse_equiv
import s04_1021_wide_root_inverse
import s04_1021_wide_four_sound
import s04_1021_wide_cell_fibre
import s04_1021_wide_extend_points
import SearchLift19Graph

namespace Q473Plus.Effect.FiniteProof.Atlas1021
open Project19 Atlas Atlas.Query
open Payload Leaf19 Degree SearchProgramRoot Extend19 Payload.GeometricFamily
open Q473.CE74.FirstInverse
noncomputable section

-- Open obligation for the original family: identify the quotient below with
-- its geometric fibre. nativeRootCount only requires a surjective cover,
-- and coefficientFamilyEmbedding lands in a chart-specific target.
-- checkedAtlas therefore concerns the indicated quotient only.
section Glue
variable {I K : Type} [Field K] {J : I → Type} {d : ℕ}
abbrev Coord (J : I → Type) (K : Type) (d : ℕ) (i : I) := J i × Fin d → K

/-- The equivalence relation is the identification on chart overlaps.
Its restriction to each chart is diagonal by the chart embedding. -/
structure Gluing (J : I → Type) (K : Type) (d : ℕ) where
  overlap : Setoid (Σ i, Coord J K d i)
  diagonal : ∀ i (u v : Coord J K d i), overlap.r ⟨i,u⟩ ⟨i,v⟩ → u = v

/-- Realize overlap by coincidence in the common target of the chart embeddings. -/
def ofEmbeddings {Y : Type} (φ : ∀ i, Coord J K d i ↪ Y) : Gluing J K d where
  overlap := Setoid.ker (fun t : Σ i, Coord J K d i => φ t.1 t.2)
  diagonal i u v h := (φ i).injective h

variable (L : ∀ i, List (MvPolynomial (J i) K)) (G : Gluing J K d)

def pt (i : I) (u : Coord J K d i) : Quotient G.overlap :=
  Quotient.mk G.overlap ⟨i,u⟩

def valid (i : I) (a : Fin d → K) (u : Coord J K d i) : Prop :=
  (∀ p ∈ rootEquations (L i) d, MvPolynomial.eval (Sum.elim a u) p = 0) ∧
  MvPolynomial.eval (Sum.elim a u) (separableOpen K (J i) d) ≠ 0

def charts : Q473.CE74.FirstInverse.Atlas K (Fin d → K) (Quotient G.overlap)
    I (Coord J K d) (fun _ => Unit) where
  R a y := ∃ i u, valid L i a u ∧ pt G i u = y
  P := valid L
  point := pt G
  f i a u _ := MvPolynomial.eval (Sum.elim a u) (separableOpen K (J i) d)
  cover _ _ := Iff.rfl
  inj i _ u v _ _ h := G.diagonal i u v (Quotient.exact h)
  nz _ _ _ h _ := h.2

variable [LinearOrder I] [Fintype I] (a : Fin d → K)

theorem firstPoint (y : {y // (charts L G).R a y}) (i : I)
    (hi : (encode (charts L G) a y).i = i) :
    ∃ z : inverseRootPairs (L i) d a, pt G i z.val.1 = y.val ∧
      ∀ k, k < i → ∀ w, valid L k a w → pt G k w ≠ y.val := by
  subst i
  let q := encode (charts L G) a y
  have eq : pt G q.i q.u = y.val := congrArg Prod.snd (encode_projection (charts L G) a y)
  refine ⟨⟨(q.u, q.v ()), q.valid.1, q.inverse ()⟩, eq, ?_⟩
  intro k hk w hw h
  exact q.first k hk w hw (h.trans eq.symm)

theorem partitionSample {m : ℕ} (s : Fin m ↪ {y // (charts L G).R a y}) :
    ∃ tag : Fin m → I,
      (∀ t, tag t = (encode (charts L G) a (s t)).i) ∧
      (∑ i, Fintype.card {t // tag t = i}) = m ∧
      ∀ i, ∃ p : {t // tag t = i} ↪ inverseRootPairs (L i) d a,
        ∀ t, pt G i (p t).val.1 = (s t.val).val ∧
          ∀ k, k < i → ∀ w, valid L k a w → pt G k w ≠ (s t.val).val := by
  let tag := fun t => (encode (charts L G) a (s t)).i
  refine ⟨tag, fun _ => rfl, ?_, ?_⟩
  · simpa only [Fintype.card_sigma, Fintype.card_fin] using
      Fintype.card_congr (Equiv.sigmaFiberEquiv tag)
  · intro i
    choose p hp using fun t : {t // tag t = i} => firstPoint L G a (s t.val) i t.property
    have hinj : Function.Injective p := by
      intro t u h
      apply Subtype.ext
      apply s.injective
      apply Subtype.ext
      exact (hp t).1.symm.trans ((congrArg (fun z : inverseRootPairs (L i) d a =>
        pt G i z.val.1) h).trans (hp u).1)
    exact ⟨⟨p,hinj⟩, hp⟩

theorem excludeBound (b : ℕ) :
    (¬ Nonempty (Fin (b+1) ↪ Q473.CE74.FirstInverse.Code (charts L G) a)) ↔
      Finite {y // (charts L G).R a y} ∧ Nat.card {y // (charts L G).R a y} ≤ b := by
  rw [← distinct_samples (charts L G) a b, ← Lift19.lifts_card ((charts L G).R a) b]
  constructor
  · rintro h ⟨f, hi, hf⟩
    exact h ⟨⟨fun i => ⟨f i, hf i⟩, fun _ _ e => hi (congrArg Subtype.val e)⟩⟩
  · rintro h ⟨f⟩
    exact h ⟨fun i => (f i).val, fun _ _ e => f.injective (Subtype.ext e),
      fun i => (f i).property⟩

end Glue
section Checked
variable {I : Type} [LinearOrder I] [Fintype I] [Encodable I] (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, Encodable (F n)] [∀ n, DecidableEq (F n)]
    (J : I → Type) [∀ i, Finite (J i)] [∀ i, DecidableEq (J i)]
    (E : ∀ i, List (EquationCode (J i))) (D : ℕ) (c : ℕ → F 0)
    [∀ i, Encodable (J i)] (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ n, F n) (P : ℕ → Coeff) (rep : ∀ n, Payload.Represents (P n) (z n))

def checker :=
  letI := wideDecidableEq J D
  letI := wideEncodable J D
  rootCheck (inputDispatch J E D (wideStart J))
    (wideRules J D (wideInsideCheck J D baseEquiv (pointEquiv J e) F cs f N z P rep)
      (branches19Check (Lift19.read21 J F cs f N e z P rep (D := D))))

/-- Every global sample is counted exactly once. Its chart pieces carry
the same base and degree, and the checker uses the very same root labels. -/
theorem checkedAtlas (zero : cs 0 = scalarValue c)
    (j : Fin D) (gl : Gluing J (F 0) (j.val + 1)) (base : Fin (j.val + 1) → F 0)
    {m : ℕ} (s : Fin m ↪ {y // (charts (fun i => (E i).map (decodeEquation c)) gl).R base y}) :
    let polys := fun i => (E i).map (decodeEquation c)
    let occ := nativeRootOccurs polys D (wideOccurs J F cs f N)
    let test := checker F J E D cs f N e z P rep
    (∃ tag : Fin m → I,
      (∀ t, tag t = (encode (charts polys gl) base (s t)).i) ∧
      (∑ i, Fintype.card {t // tag t = i}) = m ∧
      ∀ i, ∃ p : {t // tag t = i} ↪ inverseRootPairs (polys i) (j.val+1) base,
        (∀ t, pt gl i (p t).val.1 = (s t.val).val ∧
          ∀ k, k < i → ∀ w, valid polys k base w → pt gl k w ≠ (s t.val).val) ∧
        occ (.inl (label (i,j))) (Fintype.card {t // tag t = i}) ∧
        ∀ u t, test (.inl (label (i,j))) u t = true →
          sampleCheck occ (Fintype.card {t // tag t = i}) u) ∧
    (∀ x u t, test x u t = true → ∀ k, occ x k → sampleCheck occ k u) := by
  intro polys occ test
  have safe : ∀ x u t, test x u t = true → ∀ k, occ x k → sampleCheck occ k u :=
    wideFourSound1021 F J E D c cs f N e z P rep zero
  obtain ⟨tag,firstTag,card,pieces⟩ := partitionSample polys gl base s
  refine ⟨⟨tag,firstTag,card,?_⟩,safe⟩
  intro i
  obtain ⟨p,hp⟩ := pieces i
  let k := Fintype.card {t // tag t = i}
  have hit : occ (.inl (label (i,j))) k := by
    apply (nativeRootInverseIff polys D (wideOccurs J F cs f N) (label (i,j)) k).mpr
    exact ⟨(i,j), read_label _, base, ⟨(Fintype.equivFin {t // tag t = i}).symm.toEmbedding.trans p⟩⟩
  exact ⟨p,hp,hit,fun u t h => safe _ u t h k hit⟩
end Checked

section Cells
open WideFibre1021
variable {I : Type} {J : I → Type} {D : ℕ} {x : WidthKey I D}
    {K : Type} [Field K] (c : ℕ → K) (b : baseIndex x → K)
    (qs : List (EquationCode (baseIndex x ⊕ pointIndex J x)))
    (a : wideTables J x) (s : Finset (pointIndex J x → K))

theorem coverCells (bound : Fin (wideCells J D (x := x) qs a).length → ℕ)
    (hb : ∀ i, sample c b ((wideCells J D (x := x) qs a).get i) s ≤ bound i) :
    (∀ y, WideFibre1021.holds c b y a ↔
      ∃! i, WideFibre1021.holds c b y ((wideCells J D (x := x) qs a).get i)) ∧
    sample c b a s ≤ ∑ i, bound i ∧
    ((∀ y, ¬ WideFibre1021.holds c b y a) → sample c b a s = 0) :=
  ⟨unique_leaf c b qs a, sample_bound c b qs a s bound hb, empty_sample c b a s⟩
end Cells

/-- On the very sample being counted, the selected lift is unique.
Different lifts contribute disjoint fibres of this function. -/
theorem boundedGraph {m : ℕ} {Y : Type} (L : Y → Prop)
    (graph child : Fin m → Y → Prop) (D b : ℕ)
    (few : ¬ ∃ g : Fin (D+1) → Y, Function.Injective g ∧ ∀ i, L (g i))
    (total : ¬ ∃ x, ¬ ∃ y, graph x y)
    (single : ¬ ∃ x y z, graph x y ∧ graph x z ∧ y ≠ z)
    (validGraph : ∀ x y, graph x y → L y ∧ child x y)
    (bound : ∀ y, L y → Nat.card {x // child x y} ≤ b) :
    (∃ g : Fin m → {y // L y}, ∀ x, child x (g x).val ∧
      ∀ y, graph x y ↔ y = (g x).val) ∧ m ≤ D * b := by
  classical
  obtain ⟨hf, hd⟩ := (Lift19.lifts_card L D).mp few
  letI : Fintype {y // L y} := Fintype.ofFinite _
  have hex (x : Fin m) : ∃ y, graph x y := by
    by_contra h
    exact total ⟨x,h⟩
  choose g hg using hex
  let p : Fin m → {y // L y} := fun x => ⟨g x,(validGraph x _ (hg x)).1⟩
  have good (x : Fin m) : child x (p x).val := (validGraph x _ (hg x)).2
  refine ⟨⟨p,fun x => ⟨good x,fun y => ⟨?_,?_⟩⟩⟩,?_⟩
  · intro h
    by_contra ne
    exact single ⟨x,y,g x,h,hg x,ne⟩
  · rintro rfl
    exact hg x
  · let B := fun y : {y // L y} => {x // child x y.val}
    let q : Fin m → Σ y, B y := fun x => ⟨p x,x,good x⟩
    have inj : Function.Injective q := by
      intro u v h
      exact congrArg (fun t : Σ y, B y => t.2.val) h
    have le := Nat.card_le_card_of_injective q inj
    rw [Nat.card_fin, Nat.card_sigma] at le
    refine le.trans ((Finset.sum_le_sum (s := Finset.univ) (fun (y : {y // L y}) _ => bound y.val y.property)).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Nat.card_eq_fintype_card] at hd
    exact Nat.mul_le_mul_right b hd

section ActualLift
open Lift19

-- Extract the graph from the very table accepted by the reader.  The
-- rational graph is obtained by descent, not supplied as a separate test.
theorem checkedTableBound {α : Type} {occ : α → ℕ → Prop} {a b : α}
    {d m Bnd : ℕ} (w : Branches19Tables occ a d b)
    (hm : occ a m) (hb : ∀ k, occ b k → k ≤ Bnd) :
    sampleCheck occ m (.branches d b) ∧ m ≤ d * Bnd := by
  classical
  refine ⟨branches19Sample w m hm, ?_⟩
  cases w with
  | @checked B X C Y K Ω _ _ _ _ _ _ _ _ _ _ n e c c' p q p' q' src dst L rows base point degree tests =>
    rw [src] at hm
    obtain ⟨u,s,rfl,hs⟩ := hm
    let idx := (Fintype.equivFinOfCardEq (show Fintype.card ↥s = s.card by simp)).symm
    let v : Fin s.card → X → K := fun i => (idx i).val
    let j : (Fin n → K) → (Fin n → Ω) := fun z => algebraMap K Ω ∘ z
    have ji : Function.Injective j := by
      intro z z' hz
      exact funext fun k => (algebraMap K Ω).injective (congrFun hz k)
    let G := fun (i : Fin s.card) (y : Fin n → Ω) => Lift19.chartGraph (rows u (v i)) y
    let child := fun (i : Fin s.card) (z : Fin n → K) =>
      satisfies (p'.map (decodeEquation c')) (q'.map (decodeEquation c'))
        (Sum.elim (Sum.elim u z ∘ base) (v i ∘ point))
    have ht (i : Fin s.card) := tests u (v i) (hs _ (idx i).property)
    have total (i : Fin s.card) : ∃ z, G i (j z) := by
      obtain ⟨y,hy⟩ := (ht i).1.exists
      have fixed (k : Fin n) : y k ∈ Set.range (algebraMap K Ω) := by
        rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
        intro τ
        exact congrFun ((ht i).1.unique (Lift19.chart_stable (rows u (v i)) y τ hy) hy) k
      have ex (k : Fin n) : ∃ z : K, algebraMap K Ω z = y k := fixed k
      choose z hz using ex
      refine ⟨z, ?_⟩
      rw [show j z = y from funext hz]
      exact hy
    have bound (z : Fin n → K) (_ : L u (j z)) :
        Nat.card {i // child i z} ≤ Bnd := by
      let g : {i // child i z} ↪ (Y → K) :=
        ⟨fun i => lift19Point point (v i.val), by
          intro i k h
          exact Subtype.ext (idx.injective (Subtype.ext ((lift19Point (K := K) point).injective h)))⟩
      apply hb
      rw [dst]
      refine ⟨Sum.elim u z ∘ base, Finset.univ.map g, ?_, ?_⟩
      · simp [Nat.card_eq_fintype_card]
      · intro y hy
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
        exact i.property
    refine (boundedGraph (fun z => L u (j z)) (fun i z => G i (j z)) child d Bnd
      ?_ ?_ ?_ ?_ bound).2
    · rintro ⟨g,hg,hl⟩
      exact degree u ⟨j ∘ g, ji.comp hg, hl⟩
    · rintro ⟨i,hi⟩
      exact hi (total i)
    · rintro ⟨i,y,z,hy,hz,hne⟩
      exact hne (ji ((ht i).1.unique hy hz))
    · exact fun i z h => ⟨(ht i).2.1 _ h, (ht i).2.2 z h⟩

variable {I : Type} (J : I → Type) {D : ℕ}
    (F : ℕ → Type) [∀ t, Field (F t)] [∀ t, NumberField (F t)]
    [∀ t, Encodable (F t)] [∀ t, DecidableEq (F t)]
    (cs : ∀ t, ℕ → F t) (f : ∀ t, F t →+* F (t+1)) (N : ℕ → ℕ)
    {r : I → ℕ} (e : ∀ i, J i ≃ Fin (r i))
    (z : ∀ t, F t) (P : ℕ → Coeff) (rep : ∀ t, Payload.Represents (P t) (z t))

theorem checkedReadBound [∀ i, DecidableEq (J i)] (a b : wideNode J D)
    (k d m Bnd : ℕ) (ok : read21 J F cs f N e z P rep a k = some (d,b))
    (hm : wideOccurs J F cs f N a m)
    (hb : ∀ t, wideOccurs J F cs f N b t → t ≤ Bnd) :
    sampleCheck (wideOccurs J F cs f N) m (.branches d b) ∧ m ≤ d * Bnd :=
  checkedTableBound (read21_sound J F cs f N e z P rep a k d b ok) hm hb

#print axioms checkedTableBound
#print axioms checkedReadBound
end ActualLift

section Extension
variable {I : Type} {J : I → Type} {D : ℕ} {x : WidthKey I D}
    [DecidableEq (baseIndex x)] [DecidableEq (pointIndex J x)]
    [Encodable (baseIndex x)] [Encodable (pointIndex J x)]
    (F : ℕ → Type) [∀ n, Field (F n)]
    (cs : ∀ n, ℕ → F n) (f : ∀ n, F n →+* F (n+1)) (N : ℕ → ℕ)

theorem extendCells (a b : wideTables J x) (t : ℕ)
    (ok : layerCheck (fun v : wideTables J x => v.2.1) (fun v : wideTables J x => v.2.2) N Prod.fst a (.extend b) t = true) :
    ∃ g : F a.1 →+* F b.1, ∀ u : baseIndex x → F a.1,
      (∀ y, widePoint (fun v : wideTables J x => v.2.1) (fun v : wideTables J x => v.2.2) F cs f N Prod.fst a u y ↔
        widePoint (fun v : wideTables J x => v.2.1) (fun v : wideTables J x => v.2.2) F cs f N Prod.fst b (g ∘ u) (g ∘ y)) ∧
      ∃ j : {y // widePoint (fun v : wideTables J x => v.2.1) (fun v : wideTables J x => v.2.2) F cs f N Prod.fst a u y} ↪
          {y // widePoint (fun v : wideTables J x => v.2.1) (fun v : wideTables J x => v.2.2) F cs f N Prod.fst b (g ∘ u) y},
        ∀ y, (j y).val = g ∘ y.val :=
  wideExtendPoints (fun v : wideTables J x => v.2.1) (fun v : wideTables J x => v.2.2) F cs f N Prod.fst a b t ok
end Extension

#print axioms firstPoint
#print axioms partitionSample
#print axioms excludeBound
#print axioms checkedAtlas
#print axioms coverCells
#print axioms boundedGraph
#print axioms extendCells
end
end Q473Plus.Effect.FiniteProof.Atlas1021
