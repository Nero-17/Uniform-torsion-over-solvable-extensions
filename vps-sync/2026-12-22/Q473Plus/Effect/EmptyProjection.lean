import Q473Plus.Effect.RepresentedCount
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] (P : Ranked K → Prop)
variable {Input : Type} (checks : ∀ a : Subtype P, Option (ProjectionPacket P Input) → ∀ n, ProjectionChecks P a n)
theorem projection_only_empty
    (witness : ∀ a : Subtype P, 0 < a.val.r → 0 < a.val.d →
    ∃ (i : ProjectionPacket P Input) (m : ℕ) (x : Smaller (measure P) a) (y : Fin m → Smaller (measure P) a),
        readPacket P a i = .projection m x.val (fun k => (y k).val) ∧
        x.val.val.family = a.val.family.powers.basePart (checks a (some i) m).V ∧
        (∀ k, (y k).val.val.family = a.val.family.powers.fibrePart (checks a (some i) m).V k.val) ∧
        ∀ z : Spec (CommRingCat.of K) ⟶ a.val.family.powers.W m,
          z ≫ a.val.family.powers.q m ≫ a.val.family.t = 𝟙 _ →
          z (IsLocalRing.closedPoint K) ∉ (checks a (some i) m).V m )
    (a : Subtype P) (k : ℕ) (occ : a.val.family.occurs k) : k ≤ 0 := by
  by_cases hz : a.val.r = 0 ∨ a.val.d = 0
  · cases empty_split a.val hz k occ with
    | finite h => exact h
  obtain ⟨i,m,x,y,_,base,fib,avoid⟩ := witness a (by omega) (by omega)
  let child : ℕ → Smaller (measure P) a := fun j => if h : j < m then y ⟨j,h⟩ else x
  have rep : Represents (fun c : Smaller (measure P) a => c.val.val.family.occurs)
      (.power m x child) k := by
    refine a.val.family.powers.represents_power (checks a (some i) m).V
      (fun c : Smaller (measure P) a => c.val.val.family) m _ _ base ?_ avoid occ
    intro j hj
    simp only [child,hj,↓reduceDIte]
    exact fib ⟨j,hj⟩
  have le := rep.le_evaluate (fun _ => 0) (fun b n hn =>
    projection_only_empty witness b.val n hn)
  have zero (n : ℕ) : projectionBound 0 (fun _ => 0) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [projectionBound,ih]
  simpa only [Strata.evaluate,zero] using le
termination_by measure P a
decreasing_by exact b.property
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
