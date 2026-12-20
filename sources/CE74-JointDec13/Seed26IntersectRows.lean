import HilbertIntersection
import AtlasSeed25Rows
namespace Q473Plus.Effect.FiniteProof.Project19
open Payload hiding holds
open Extend19 CategoryTheory AlgebraicGeometry Payload.GeometricFamily
  Payload.GeometricFamily.Ranked Payload.GeometricFamily.Ranked.ChildTags Atlas Atlas.Query
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
set_option synthInstance.maxSize 5200
set_option maxHeartbeats 4400000
set_option Elab.async false
set_option maxRecDepth 4096
variable {I : Type} {J : I → Type} {D : ℕ}
    {F : ℕ → Type} [∀ n, Field (F n)] [∀ n, NumberField (F n)]
    [∀ n, DecidableEq (F n)] [∀ n, Encodable (F n)] {a : wideNode J D}
    (z : DiagramData J F a)
    (w : ℕ → ℕ)
    (slots : ∀ j, PrefixSlots (baseIndex a.1) (pointIndex J a.1) j ≃ Fin (w j))
    (chart : ∀ j, Query (F a.2.1) (Fin (w j)))
    {b : Ranked (F a.2.1)} {n : ℕ} (C : SeedAtlas b n) (i : ℕ)
    (q : Query (F a.2.1) (Fin C.m))
local notation "L" => AlgebraicClosure (F (Prod.fst (Sigma.snd a)))


variable {G : ℕ → Type*} (forget : ∀ j, G (j+1) → G j)
    (lowerPoint : ∀ j, G j → ↥(b.family.powers.W j))
    (lowerCoord : ∀ j, G j → Fin (w j) → AlgebraicClosure (F a.2.1))
    (B : SeedAtlas b n) (width : B.m = w n)
    (evalTop : G n → (B.R →ₐ[F a.2.1] AlgebraicClosure (F a.2.1)))

noncomputable def seed26IntersectCoord (j : ℕ) (v : G j) (r : Fin (w j)) :
    AlgebraicClosure (F a.2.1) :=
  if h : j = n then
    evalTop (cast (congrArg G h) v) (B.x (Fin.cast ((congrArg w h).trans width.symm) r))
  else lowerCoord j v r

noncomputable def seed26IntersectPoint (j : ℕ) (v : G j) : ↥(b.family.powers.W j) :=
  if h : j = n then
    cast (congrArg (fun k => ↥(b.family.powers.W k)) h.symm)
      (Payload.chartPoint B.chart (evalTop (cast (congrArg G h) v))
        (IsLocalRing.closedPoint (AlgebraicClosure (F a.2.1))))
  else lowerPoint j v

local notation "coord" => (seed26IntersectCoord (a := a) (F := F) (w := w) (lowerCoord := lowerCoord)
  (B := B) (width := width) (evalTop := evalTop))
local notation "underlying" => (seed26IntersectPoint (a := a) (F := F) (lowerPoint := lowerPoint)
  (B := B) (evalTop := evalTop))

theorem seed26IntersectRows [(b.family.powers.W n).IsSeparated]
    (baseMap : C.chart ≫ (b.family.powers.q n ≫ b.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap (F a.2.1) C.R)))
    (sourceMap : B.chart ≫ (b.family.powers.q n ≫ b.family.t) =
      Spec.map (CommRingCat.ofHom (algebraMap (F a.2.1) B.R)))
    (cs : ∀ j, ℕ → F j)
    (f : ∀ j, F j →+* F (j+1)) (N : ℕ → ℕ)
    (image : ∀ j x, holds id (chart j) x ↔ ∃ t, coord j t = x)
    (base : ∀ j u k, coord j (forget j u) (slots j (.inl k)) =
      coord (j+1) u (slots (j+1) (.inl k)))
    (tail : ∀ j u (k : Fin j) r, coord j (forget j u) (slots j (.inr (k,r))) =
      coord (j+1) u (slots (j+1) (.inr (k.succ,r))))
    (sound : ∀ j x t, holds id (chart j) x → (∃ v, coord j v = x ∧ underlying j v = t) →
      ∀ y, x = y ∘ seed23Forget w slots j → holds id (chart (j+1)) y →
        ∃ u, (∃ v, coord (j+1) v = y ∧ underlying (j+1) v = u) ∧ b.family.powers.p j u = t)
    (lift : ∀ j < n, ∀ x t, holds id (chart j) x → (∃ v, coord j v = x ∧ underlying j v = t) →
      (∃ u, u ∈ (seedStage b n C.D C.chart C.x i).V (j+1) ∧ b.family.powers.p j u = t) →
      ∃ y u, holds id (seed23Edge (K := F a.2.1) w slots j) (Sum.elim y x) ∧
        holds id (chart (j+1)) y ∧ (∃ v, coord (j+1) v = y ∧ underlying (j+1) v = u) ∧ b.family.powers.p j u = t ∧
        u ∈ (seedStage b n C.D C.chart C.x i).V (j+1)) :
    ∃ link : Query (F a.2.1) (Fin C.m ⊕ Fin (w n)),
      (∀ (T : Type) [Field T] [Algebra (F a.2.1) T] (x : Fin (w n) → T) y t,
        holds id link (Sum.elim y x) → holds id link (Sum.elim t x) → y = t) ∧
      (∀ (x : Fin (w n) → AlgebraicClosure (F a.2.1)) t, holds id (chart n) x → (∃ v, coord n v = x ∧ underlying n v = t) →
        (holds id (seed23Domain C i link) x ↔ t ∈ (seedStage b n C.D C.chart C.x i).V n)) ∧
      let d := orderedSeed23 z w slots chart (seed23Edge w slots) n
        (seed23Domain C i link) (seed23LinkGraph C i link) (Query.both (patchBase C.E) q)
      ∀ (_restricts : ∀ j < n, ∀ x : Fin (z.width j) → L,
      holds id (((d).diagram cs f N).rows j).child x →
      holds id (((d).diagram cs f N).rows j).source x)
    (_extendChart : ∀ j < n, ∀ x : Fin (z.width j) → L,
      holds id (chart j) ((x ∘ (fun t => z.layout j (.inl t))) ∘ (slots j).symm) →
      holds id (((d).diagram cs f N).rows j).source x →
      holds id (chart (j+1)) ((x ∘ insertHead (z.layout j)) ∘ (slots (j+1)).symm))
    (_closedFibre : ∀ j < n, ∀ x : Fin (z.width j) → L, ∀ u,
      (∃ v, coord (j+1) v = ((x ∘ insertHead (z.layout j)) ∘ (slots (j+1)).symm) ∧ underlying (j+1) v = u) →
      b.family.powers.p j u ∈ (seedStage b n C.D C.chart C.x i).V j →
      holds id (((d).diagram cs f N).rows j).source x →
      (holds id (((d).diagram cs f N).rows j).child x ↔
        u ∉ (seedStage b n C.D C.chart C.x i).V (j+1))),
    ∀ j < n, holds id (((d).diagram cs f N).rows j).fwd (Empty.elim : Empty → L) ∧
      holds id (((d).diagram cs f N).rows j).bwd (Empty.elim : Empty → L) := by
  obtain ⟨raw,spec⟩ := hilbertIntersection C B baseMap sourceMap
  have transport : ∀ (p : ℕ) (h : B.m = p),
      ∃ link : Query (F a.2.1) (Fin C.m ⊕ Fin p),
        (∀ (T : Type) [Field T] [Algebra (F a.2.1) T] (x : Fin p → T) y t,
          holds id link (Sum.elim y x) → holds id link (Sum.elim t x) → y = t) ∧
        (∀ (x : Fin p → L) t, chartPoint B (x ∘ Fin.cast h) t →
          (holds id (seed23Domain C i link) x ↔ t ∈ (seedStage b n C.D C.chart C.x i).V n)) := by
    intro p h
    subst p
    refine ⟨raw,fun T _ _ => (spec T i).1,?_⟩
    intro x t hx
    have ht : chartPoint B x t := hx
    exact (spec L i).2.2 x t (((spec L i).2.1 x).mpr ⟨t,ht⟩) ht
  obtain ⟨link,single,top⟩ := transport (w n) width
  have initial : ∀ (x : Fin (w n) → AlgebraicClosure (F a.2.1)) t, holds id (chart n) x → (∃ v, coord n v = x ∧ underlying n v = t) →
      (holds id (seed23Domain C i link) x ↔ t ∈ (seedStage b n C.D C.chart C.x i).V n) := by
    rintro x t _ ⟨v,rfl,rfl⟩
    apply top
    refine ⟨evalTop v,?_,?_⟩
    · intro k
      simp [seed26IntersectCoord, Function.comp_apply]
    · simp [seed26IntersectPoint, Payload.chartPoint]
  refine ⟨link,single,initial,?_⟩
  exact fun restricts extendChart closedFibre =>
    seed25Rows z w slots chart C i link q forget underlying coord cs f N image base tail
      initial sound lift restricts extendChart closedFibre

#print axioms seed26IntersectRows
end Q473Plus.Effect.FiniteProof.Project19
