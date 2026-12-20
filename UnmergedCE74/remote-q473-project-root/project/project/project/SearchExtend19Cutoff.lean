import SearchExtend19Prefix

namespace Q473Plus.Effect.FiniteProof.Extend19
variable {ι : Type}

def cutoff (ts : List (EquationCode ι)) : ℕ :=
  ((ts.flatMap (fun t => t.map Prod.fst)).toFinset.sup id) + 1

theorem belowCutoff (ts : List (EquationCode ι)) :
    ∀ t ∈ ts, ∀ u ∈ t, u.1 < cutoff ts := by
  intro t ht u hu
  apply Nat.lt_succ_of_le
  have h : u.1 ∈ (ts.flatMap (fun t => t.map Prod.fst)).toFinset :=
    List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr ⟨u,hu,rfl⟩⟩)
  exact Finset.le_sup (f := id) h

theorem transferAtCutoff {K L : Type} [Field K] [Field L]
    (c : ℕ → K) (d : ℕ → L) (f : K →+* L) (ts : List (EquationCode ι)) :
    ts.map (decodeEquation (prefixCoeff c d f (cutoff ts))) =
      (ts.map (decodeEquation c)).map (MvPolynomial.map f) :=
  prefixTables c _ f (cutoff ts) ts (fun _ hi => by simp [prefixCoeff, hi]) (belowCutoff ts)

#print axioms transferAtCutoff
end Q473Plus.Effect.FiniteProof.Extend19
