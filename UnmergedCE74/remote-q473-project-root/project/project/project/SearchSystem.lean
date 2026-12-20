import SearchPseudo

namespace Q473Plus.Effect.FiniteProof
open Polynomial

variable {K E : Type*} [Field K] [Field E]

def systemRoot (f : K →+* E) (x : E) (ps : List K[X]) : Prop :=
  ∀ p ∈ ps, eval₂ f x p = 0

theorem systemRoot_split (f : K →+* E) (x : E) (a b : List K[X]) (p : K[X]) :
    systemRoot f x (a ++ p :: b) ↔ systemRoot f x (a ++ b) ∧ eval₂ f x p = 0 := by
  constructor
  · intro h
    refine ⟨?_, h p (by simp)⟩
    intro r hr
    apply h
    rcases List.mem_append.mp hr with ha | hb
    · exact List.mem_append.mpr (Or.inl ha)
    · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hb))
  · rintro ⟨h, hp⟩ r hr
    rcases List.mem_append.mp hr with ha | hb
    · exact h r (List.mem_append.mpr (Or.inl ha))
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hp
    · exact h r (List.mem_append.mpr (Or.inr hb))

variable {p q : K[X]} {a b : List K[X]}

/-- The divisor survives at another position on either side of the replaced entry. -/
theorem systemRoot_pseudo (f : K →+* E) (x : E) (hq : q ≠ 0) (hm : q ∈ a ++ b) :
    systemRoot f x (a ++ pseudoStep p q :: b) ↔ systemRoot f x (a ++ p :: b) := by
  rw [systemRoot_split, systemRoot_split f x a b p]
  constructor
  · rintro ⟨h, he⟩
    exact ⟨h, ((pseudoStep_common (p := p) f x hq).mp ⟨he, h q hm⟩).1⟩
  · rintro ⟨h, he⟩
    exact ⟨h, ((pseudoStep_common (p := p) f x hq).mpr ⟨he, h q hm⟩).1⟩

variable [DecidableEq K]

noncomputable def equationWeight (p : K[X]) : ℕ :=
  if p = 0 then 0 else p.natDegree + 1

noncomputable def systemWeight (ps : List K[X]) : ℕ :=
  (ps.map equationWeight).sum

theorem equationWeight_pseudo (hp : p ≠ 0) (hq : q ≠ 0) (hd : q.natDegree ≤ p.natDegree) :
    equationWeight (pseudoStep p q) < equationWeight p := by
  rw [equationWeight, equationWeight, if_neg hp]
  split
  · exact Nat.zero_lt_succ _
  · rename_i hn
    exact Nat.succ_lt_succ ((pseudoStep_drop hp hq hd).resolve_left hn)

theorem systemWeight_pseudo (a b : List K[X]) (hp : p ≠ 0) (hq : q ≠ 0)
    (hd : q.natDegree ≤ p.natDegree) :
    systemWeight (a ++ pseudoStep p q :: b) < systemWeight (a ++ p :: b) := by
  simp only [systemWeight, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  have h := equationWeight_pseudo hp hq hd
  omega

theorem system_pseudo_fuel (f : K →+* E) (x : E) (hp : p ≠ 0) (hq : q ≠ 0)
    (hm : q ∈ a ++ b) (hd : q.natDegree ≤ p.natDegree) {fuel : ℕ}
    (bound : systemWeight (a ++ p :: b) ≤ fuel + 1) :
    (systemRoot f x (a ++ pseudoStep p q :: b) ↔ systemRoot f x (a ++ p :: b)) ∧
      systemWeight (a ++ pseudoStep p q :: b) ≤ fuel := by
  exact ⟨systemRoot_pseudo f x hq hm,
    Nat.le_of_lt_succ ((systemWeight_pseudo a b hp hq hd).trans_le bound)⟩

#print axioms systemRoot_pseudo
#print axioms systemWeight_pseudo
#print axioms system_pseudo_fuel
end Q473Plus.Effect.FiniteProof
