import SearchRealized

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open FiniteProof Machine
variable {K : Type} [Field K] {a : Ranked K} {n : ℕ}

def nodePlans (w : Option (Fin n) → ℕ) (x : Option (Option (Fin n))) :
    List (Strata (Option (Option (Fin n)))) :=
  match x with
  | none => plans (.project (some none) (stageFibres n))
  | some i => [.finite (w i)]

def nodeRead (w : Option (Fin n) → ℕ) (j : ℕ) :
    Option (Option (Option (Fin n)) × List (Strata (Option (Option (Fin n))))) :=
  (Encodable.decode (α := Option (Option (Fin n))) j).map fun x => (x,nodePlans w x)

theorem node_halts (w : Option (Fin n) → ℕ) :
    ∃ m, Derives (readPlans (nodeRead w)) (none,m) := by
  have ok (x : Option (Option (Fin n))) :
      nodeRead w (Encodable.encode x) = some (x,nodePlans w x) := by
    unfold nodeRead
    rw [Encodable.encodek]
    rfl
  apply joinPlans _ _ _ _ (ok none)
  intro y hy
  cases y with
  | none => simp [nodePlans,plans,support,stageFibres,List.mem_ofFn] at hy
  | some i =>
    apply joinPlans _ _ _ _ (ok (some i))
    simp [nodePlans,support]

def nodeBound (w : Option (Fin n) → ℕ) : ℕ :=
  (bound (readPlans (nodeRead w)) none (node_halts w)).val

theorem Stage.node_correct (s : Stage a n) (h : s.Valid)
    (sample : ∀ m, a.family.occurs m →
      sampleCheck (fun y => (s.actualLabels h y).family.occurs) m
        (.project (some none) (stageFibres n)))
    (w : Option (Fin n) → ℕ)
    (children : ∀ i, Degree.familyBound (s.realizedBranch h i).val.family (w i)) :
    Degree.familyBound a.family (nodeBound w) := by
  apply family_result (nodeRead w) a.family (fun y => (s.actualLabels h y).family.occurs)
    _ none (node_halts w) (fun _ hm => hm)
  intro j x ps eq m hm
  unfold nodeRead at eq
  obtain ⟨y,_,e⟩ := Option.map_eq_some_iff.mp eq
  have ex : y = x := congrArg Prod.fst e
  have ep : nodePlans w y = ps := congrArg Prod.snd e
  subst x
  subst ps
  cases y with
  | none => exact sample_rep _ _ _ (sample m hm)
  | some i =>
    obtain ⟨b,hb,⟨v⟩⟩ := hm
    obtain ⟨fin,le⟩ := children i b hb
    change Fin m ↪ (s.realizedBranch h i).val.family.points b at v
    refine ⟨.finite (w i),List.mem_cons_self,.finite ?_⟩
    exact (by simpa using Nat.card_le_card_of_injective v v.injective :
      m ≤ Nat.card ((s.realizedBranch h i).val.family.points b)).trans le

#print axioms node_halts
#print axioms Stage.node_correct
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
