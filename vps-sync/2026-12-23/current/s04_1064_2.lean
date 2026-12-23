import CommonGenerated
import Q473Plus.Effect.DimensionDrop
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query Payload
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4200

private theorem transfer1064Local {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {c m b : ℕ}
    (model sections : Query K (Fin c)) (z : Fin c → Ω)
    (E : List (Formula K (Fin b ⊕ Fin c))) (w : Formula K (Fin b ⊕ Fin c))
    (P : List (Formula K (Fin m))) (f : Formula K (Fin (m+c)))
    (G : Fin b → Formula K (Fin (m+1) ⊕ Fin c))
    (hmodel : Query.holds id model z) (hsec : Query.holds id sections z)
    (hne : ∃ y, Query.holds id (basicPatch E w) (Sum.elim y z))
    (pre : ∀ y, Query.holds id (basicPatch E w) (Sum.elim y z) →
      ∃ x, Query.holds id (vanishes (sourceParamTable P f)) (Sum.elim x z) ∧
        Query.holds id (graphEqs G) (Sum.elim x (Sum.elim y z)))
    (total : mapsToTarget (vanishes E) (vanishes (sourceParamTable P f)) (graphEqs G) z) :
    ∃ L : IntermediateField K (AlgebraicClosure K), ∃ _nf : NumberField L,
      FiniteDimensional K L ∧ (∃ β : L, IntermediateField.adjoin K {β} = ⊤) ∧
      ∃ a : Fin c → L,
        let u := fun i => (a i : AlgebraicClosure K)
        let D := fun x : Fin (m+1) → AlgebraicClosure K =>
          Query.holds id (vanishes (sourceParamTable P f)) (Sum.elim x u)
        let φ := fun (x : Fin (m+1) → AlgebraicClosure K) (i : Fin b) =>
          chartExpression x (specializeGraphParameter a (G i))
        Query.holds id model u ∧ Query.holds id sections u ∧
        (∃ x, D x) ∧ (∃ y, Query.holds id (basicPatch E w) (Sum.elim y u)) ∧
        (∀ y, Query.holds id (basicPatch E w) (Sum.elim y u) → ∃ x, D x ∧ φ x = y) ∧
        (∀ x, D x → Query.holds id (vanishes E) (Sum.elim (φ x) u)) ∧
        (∀ [DecidableEq L] (α : L) (field : Coeff) (rep : Payload.Represents field α),
          fieldDecision decideAtlas α field rep
            (closeParams a (regularGraph (.both model sections) (basicPatch E w) (vanishes E)
              (vanishes (sourceParamTable P f)) (graphEqs G))) = true) ∧
        (∀ compute : List (Formula L (Fin b)) → Set (Fin b → AlgebraicClosure K),
          ∃ O : Set (Fin (m+1) → AlgebraicClosure K), ∀ x,
            x ∈ O ↔ D x ∧ φ x ∉ compute (E.map (specializeGraphParameter a))) := by
  let joint : Query K (Fin c) := .both model sections
  obtain ⟨L,nf,fin,prim,a,cov,tt⟩ := descendRegular joint (basicPatch E w) (vanishes E)
    (vanishes (sourceParamTable P f)) (graphEqs G) z ⟨⟨hmodel,hsec⟩,hne,pre⟩ total
  refine ⟨L,nf,fin,prim,a,?_⟩
  intro u D φ
  have pair : Query.holds id model u ∧ Query.holds id sections u := cov.1
  obtain ⟨y,hy⟩ := cov.2.1
  obtain ⟨x,hx,_⟩ := cov.2.2 y hy
  refine ⟨pair.1,pair.2,⟨x,hx⟩,cov.2.1,?_,?_,?_,?_⟩
  · intro t ht
    obtain ⟨s,hs,hg⟩ := cov.2.2 t ht
    exact ⟨s,hs,funext ((graphEqs_spec a s t G).mp hg)⟩
  · intro s hs
    obtain ⟨t,ht,hg⟩ := tt s hs
    have eq : φ s = t := funext ((graphEqs_spec a s t G).mp hg)
    rw [eq]
    exact ht
  · intro dec α field rep
    apply (closeParams_spec (Ω := AlgebraicClosure K) α field rep a _).mpr
    exact (regularGraph_spec joint (basicPatch E w) (vanishes E)
      (vanishes (sourceParamTable P f)) (graphEqs G) u).mpr ⟨cov,tt⟩
  · intro compute
    exact ⟨{x | D x ∧ φ x ∉ compute (E.map (specializeGraphParameter a))}, fun _ => Iff.rfl⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

namespace Q473Plus.Effect.Payload
open TopologicalSpace Order

/-- Project the good locus in reverse order, starting with the transferred
domain. Each fibre is taken over the actual image of the preceding open. -/
private theorem projection1064Local
    {Y : Type*} [TopologicalSpace Y] [IrreducibleSpace Y]
    {V E : Set Y} (vo : IsOpen V) (vn : V.Nonempty)
    (ec : IsClosed E) (ep : E ≠ Set.univ)
    (X : ℕ → Type*) [∀ i, TopologicalSpace (X i)]
    (n : ℕ) (f : X 0 → Y) (fc : Continuous f) (cover : V ⊆ Set.range f)
    (p : ∀ i, X i → X (i+1)) (po : ∀ i, i < n → IsOpenMap (p i))
    (U : ∀ i, Set (X i)) (init : U 0 = f ⁻¹' Eᶜ)
    (step : ∀ i, i < n → U (i+1) = p i '' U i)
    [IrreducibleSpace (X n)] {d : ℕ} (bd : topologicalKrullDim (X n) ≤ d) :
    (∀ i, i ≤ n → IsOpen (U i) ∧ (U i).Nonempty) ∧
    topologicalKrullDim ↥((U n)ᶜ : Set (X n)) < d ∧
    ∀ i, i < n → ∀ b ∈ U (i+1),
      ∀ [IrreducibleSpace ↥(p i ⁻¹' {b})], ∀ r : ℕ,
        topologicalKrullDim ↥(p i ⁻¹' {b}) ≤ r →
        topologicalKrullDim ↥((Subtype.val ⁻¹' U i : Set ↥(p i ⁻¹' {b}))ᶜ) < r := by
  have en : Eᶜ.Nonempty := Set.nonempty_compl.mpr ep
  obtain ⟨y, hy, he⟩ := nonempty_preirreducible_inter vo ec.isOpen_compl vn en
  obtain ⟨x, hx⟩ := cover hy
  have good : ∀ i, i ≤ n → IsOpen (U i) ∧ (U i).Nonempty := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [init]
      exact ⟨ec.isOpen_compl.preimage fc, x, show f x ∈ Eᶜ by rw [hx]; exact he⟩
    | succ i ih =>
      intro hi
      have lt : i < n := hi
      obtain ⟨ho, hn⟩ := ih (Nat.le_of_lt lt)
      rw [step i lt]
      exact ⟨po i lt _ ho, hn.image _⟩
  refine ⟨good, complement_dim_lt bd (good n le_rfl).1 (good n le_rfl).2, ?_⟩
  intro i hi b hb inst r dim
  rw [step i hi] at hb
  exact fibre_dim_lt (p i) dim (good i (Nat.le_of_lt hi)).1 hb

end Q473Plus.Effect.Payload

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Q473Plus.Effect Q473Plus.Effect.FiniteProof
open Atlas Atlas.Query Payload
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4200

open TopologicalSpace Order
theorem transferAndDescend1064 {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [IsAlgClosed Ω] {c m b : ℕ}
    (model sections : Query K (Fin c)) (z : Fin c → Ω)
    (E : List (Formula K (Fin b ⊕ Fin c))) (w : Formula K (Fin b ⊕ Fin c))
    (P : List (Formula K (Fin m))) (f : Formula K (Fin (m+c)))
    (G : Fin b → Formula K (Fin (m+1) ⊕ Fin c))
    (hmodel : Query.holds id model z) (hsec : Query.holds id sections z)
    (hne : ∃ y, Query.holds id (basicPatch E w) (Sum.elim y z))
    (pre : ∀ y, Query.holds id (basicPatch E w) (Sum.elim y z) →
      ∃ x, Query.holds id (vanishes (sourceParamTable P f)) (Sum.elim x z) ∧
        Query.holds id (graphEqs G) (Sum.elim x (Sum.elim y z)))
    (total : mapsToTarget (vanishes E) (vanishes (sourceParamTable P f)) (graphEqs G) z) :
    ∃ L : IntermediateField K (AlgebraicClosure K), ∃ _nf : NumberField L,
      FiniteDimensional K L ∧ (∃ β : L, IntermediateField.adjoin K {β} = ⊤) ∧
      ∃ a : Fin c → L,
        let u := fun i => (a i : AlgebraicClosure K)
        let D := fun x : Fin (m+1) → AlgebraicClosure K =>
          Query.holds id (vanishes (sourceParamTable P f)) (Sum.elim x u)
        let φ := fun (x : Fin (m+1) → AlgebraicClosure K) (i : Fin b) =>
          chartExpression x (specializeGraphParameter a (G i))
        Query.holds id model u ∧ Query.holds id sections u ∧
        (∃ x, D x) ∧ (∃ y, Query.holds id (basicPatch E w) (Sum.elim y u)) ∧
        (∀ y, Query.holds id (basicPatch E w) (Sum.elim y u) → ∃ x, D x ∧ φ x = y) ∧
        (∀ x, D x → Query.holds id (vanishes E) (Sum.elim (φ x) u)) ∧
        (∀ [DecidableEq L] (α : L) (field : Coeff) (rep : Payload.Represents field α),
          fieldDecision decideAtlas α field rep
            (closeParams a (regularGraph (.both model sections) (basicPatch E w) (vanishes E)
              (vanishes (sourceParamTable P f)) (graphEqs G))) = true) ∧
        (∀ compute : List (Formula L (Fin b)) → Set (Fin b → AlgebraicClosure K),
          ∃ O : Set (Fin (m+1) → AlgebraicClosure K), ∀ x,
            x ∈ O ↔ D x ∧ φ x ∉ compute (E.map (specializeGraphParameter a))) ∧
        ∀ (Y : Type) [TopologicalSpace Y] [IrreducibleSpace Y]
          (coord : Y → Fin b → AlgebraicClosure K) (_inj : Function.Injective coord)
          (_target : Set.range coord = {y | Query.holds id (vanishes E) (Sum.elim y u)})
          (V : Set Y) (_patch : ∀ y, y ∈ V ↔ Query.holds id (basicPatch E w) (Sum.elim (coord y) u))
          (_vo : IsOpen V)
          (compute : List (Formula L (Fin b)) → Set (Fin b → AlgebraicClosure K))
          (bad : Set Y) (_bad : bad = coord ⁻¹' compute (E.map (specializeGraphParameter a)))
          (_ec : IsClosed bad) (_ep : bad ≠ Set.univ)
          (X : ℕ → Type) [∀ i, TopologicalSpace (X i)]
          (n : ℕ) (src : X 0 → Fin (m+1) → AlgebraicClosure K)
          (_dom : Set.range src = {x | D x})
          (f : X 0 → Y) (_graph : ∀ x, coord (f x) = φ (src x)) (_fc : Continuous f)
          (p : ∀ i, X i → X (i+1)) (_po : ∀ i, i < n → IsOpenMap (p i))
          (U : ∀ i, Set (X i))
          (_init : U 0 = {x | φ (src x) ∉ compute (E.map (specializeGraphParameter a))})
          (_step : ∀ i, i < n → U (i+1) = p i '' U i)
          [IrreducibleSpace (X n)] (d : ℕ) (_bd : topologicalKrullDim (X n) ≤ d),
          (Set.Iio n).Finite ∧
          (∀ i, i ≤ n → IsOpen (U i) ∧ (U i).Nonempty) ∧
          topologicalKrullDim ↥((U n)ᶜ : Set (X n)) < d ∧
          ∀ i, i < n → ∀ b ∈ U (i+1),
            ∀ [IrreducibleSpace ↥(p i ⁻¹' {b})], ∀ r : ℕ,
              topologicalKrullDim ↥(p i ⁻¹' {b}) ≤ r →
              topologicalKrullDim ↥((Subtype.val ⁻¹' U i : Set ↥(p i ⁻¹' {b}))ᶜ) < r := by
  obtain ⟨L,nf,fin,prim,a,hm,hs,hn,hv,hcov,ht,dec,good⟩ :=
    transfer1064Local model sections z E w P f G hmodel hsec hne pre total
  refine ⟨L,nf,fin,prim,a,?_⟩
  intro u D φ
  refine ⟨hm,hs,hn,hv,hcov,ht,dec,good,?_⟩
  intro Y ty iy coord inj target V patch vo compute bad badEq ec ep X tx n src dom g graph fc p po U init step ix d bd
  have vn : V.Nonempty := by
    obtain ⟨y,hy⟩ := hv
    obtain ⟨x,hx,eq⟩ := hcov y hy
    have mem : φ x ∈ Set.range coord := by
      rw [target]
      exact ht x hx
    obtain ⟨t,et⟩ := mem
    refine ⟨t,(patch t).2 ?_⟩
    rw [show coord t = y from et.trans eq]
    exact hy
  have cover : V ⊆ Set.range g := by
    intro y hy
    obtain ⟨x,hx,eq⟩ := hcov (coord y) ((patch y).1 hy)
    have mem : x ∈ Set.range src := by rw [dom]; exact hx
    obtain ⟨t,et⟩ := mem
    refine ⟨t,inj ?_⟩
    rw [graph,et]
    exact eq
  have initial : U 0 = g ⁻¹' badᶜ := by
    rw [init,badEq]
    ext x
    change (φ (src x) ∉ compute (E.map (specializeGraphParameter a))) ↔ (coord (g x) ∉ compute (E.map (specializeGraphParameter a)))
    rw [graph]
  exact ⟨Set.finite_Iio n, projection1064Local vo vn ec ep X n g fc cover p po U initial step bd⟩

end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
#print axioms Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags.transferAndDescend1064
