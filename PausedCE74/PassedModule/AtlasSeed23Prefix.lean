import AtlasSeed22Actual
import SearchProject21Atlas
namespace Q473Plus.Effect.FiniteProof.Project19
open Atlas Atlas.Query Payload Payload.GeometricFamily Payload.GeometricFamily.Ranked
  Payload.GeometricFamily.Ranked.ChildTags CategoryTheory AlgebraicGeometry
attribute [local instance] SeedAtlas.ringR SeedAtlas.domainR SeedAtlas.alg
variable {K Ω β ι : Type} [Field K] [Encodable K] [DecidableEq K]
    [Field Ω] [Algebra K Ω] {a : Ranked K} {n : ℕ} (C : SeedAtlas a n)
    (k : ℕ) (width : ℕ → ℕ) (slots : ∀ j, PrefixSlots β ι j ≃ Fin (width j))
    (chart : ∀ j, Query K (Fin (width j)))
    (edge : ∀ j, Query K (Fin (width (j+1)) ⊕ Fin (width j)))
    (top : Query K (Fin (width n)))

def seed23Start : ∀ j, Unit → Query K (Fin (width j)) :=
  Function.update (fun _ _ => .atom (.zero (.coeff 1))) n (fun _ => top)

def seed23Prefix (j : ℕ) : Query K (PrefixSlots β ι j) :=
  rename (slots j).symm
    (projectedQuery width chart edge (seed23Start width top) n (0,()) j)

theorem seed23Prefix_spec
    (point : ∀ j, (Fin (width j) → Ω) → ↥(a.family.powers.W j) → Prop)
    (initial : ∀ x z, holds id (chart n) x → point n x z →
      (holds id top x ↔ z ∈ (seedStage a n C.D C.chart C.x k).V n))
    (sound : ∀ j x z, holds id (chart j) x → point j x z →
      ∀ y, holds id (edge j) (Sum.elim y x) → holds id (chart (j+1)) y →
        ∃ w, point (j+1) y w ∧ a.family.powers.p j w = z)
    (lift : ∀ j x z, holds id (chart j) x → point j x z →
      ∀ w, a.family.powers.p j w = z → ∃ y, holds id (edge j) (Sum.elim y x) ∧
        holds id (chart (j+1)) y ∧ point (j+1) y w)
    (j : ℕ) (x : PrefixSlots β ι j → Ω) (z : ↥(a.family.powers.W j))
    (hx : holds id (chart j) (x ∘ (slots j).symm))
    (hz : point j (x ∘ (slots j).symm) z) :
    holds id (seed23Prefix width slots chart edge top j) x ↔
      z ∈ (seedStage a n C.D C.chart C.x k).V j := by
  have start : ∀ i s y w, holds id (chart i) y → point i y w →
      (holds id (seed23Start width top i s) y ↔ w ∈ seedSet a n C.chart C.x k i s) := by
    intro i s y w hy hw
    by_cases hi : i = n
    · subst i
      simpa only [seed23Start,seedSet,Function.update_self,seedStage_top] using
        initial y w hy hw
    · simp [seed23Start,seedSet,hi,Atlas.Query.holds,Test.holds,Formula.poly]
  rw [seed23Prefix,holds_rename]
  let v := projectedCodes nextCode n (0,()) j
  exact imageQuery_spec (W := fun i => ↥(a.family.powers.W i))
    (fun i => ⇑(a.family.powers.p i)) width chart edge (seed23Start width top)
    id point (seedSet a n C.chart C.x k) start sound lift v.1 j v.2 _ z hx hz

#print axioms seed23Prefix_spec
end Q473Plus.Effect.FiniteProof.Project19
