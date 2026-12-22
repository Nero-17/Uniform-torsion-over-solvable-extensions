import Q473Plus.Effect.BranchLabels
import Q473Plus.Effect.RealizedBranch
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked
open CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] {P : Ranked K → Prop} {a : Subtype P}

theorem handles.three {F G H I : GeometricFamily K}
    {p q r : Strata (Smaller (measure P) a)}
    (base : handles a G p) (smooth : handles a H q) (residual : handles a I r)
    (split : ∀ k, F.occurs k → G.occurs k ∨ ∃ i j, i + j = k ∧
      (i = 0 ∨ H.occurs i) ∧ (j = 0 ∨ I.occurs j)) :
    handles a F (.add p (.add q r)) := by
  intro k hk
  rcases split k hk with hb | ⟨i,j,rfl,hi,hj⟩
  · exact Represents.add (base k hb)
      ((Strata.add q r).represents_zero (fun _ => Or.inl rfl)) (by omega)
  exact Represents.add (p.represents_zero (fun _ => Or.inl rfl))
    (Represents.add (smooth.padded hi) (residual.padded hj) (le_refl (i+j))) (by omega)

theorem handles.recur (b : Smaller (measure P) a) :
    handles a b.val.val.family (.recurse b) :=
  fun _ h => .recurse (Or.inr h)

theorem handles.search (s : Candidate (Subtype P))
    (geom : realizedStep P a s) (drop : Candidate.decreases (measure P) a s = true) :
    handles a a.val.family (Candidate.compile (measure P) a s drop) :=
  fun k hk => (realized_compile P a s geom drop k hk).weaken (fun _ _ h => Or.inr h)

theorem handles.count (split : ∀ a, Strata (Smaller (measure P) a))
    (valid : ∀ a, handles a a.val.family (split a)) (x : Subtype P) :
    Q473Plus.Effect.Degree.familyBound x.val.family (countFamilies (measure P) split x) :=
  fun _ hb => count_domain_padded P split valid x hb
#print axioms handles.count
end Q473Plus.Effect.Payload.GeometricFamily.Ranked
