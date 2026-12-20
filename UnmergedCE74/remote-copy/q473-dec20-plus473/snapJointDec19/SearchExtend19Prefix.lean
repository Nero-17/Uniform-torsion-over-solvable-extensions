import SearchExtend19Syntax

namespace Q473Plus.Effect.FiniteProof.Extend19
variable {ι K L : Type} [Field K] [Field L]

theorem decodeEquation_congr_support (c d : ℕ → K) (e : EquationCode ι)
    (h : ∀ t ∈ e, c t.1 = d t.1) :
    decodeEquation c e = decodeEquation d e := by
  induction e with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a, is⟩ := t
    have ha : c a = d a := h (a, is) List.mem_cons_self
    have ht : ∀ t ∈ ts, c t.1 = d t.1 :=
      fun t ht => h t (List.mem_cons_of_mem _ ht)
    simp only [decodeEquation, ha, ih ht]

theorem prefixTables (c : ℕ → K) (d : ℕ → L) (f : K →+* L)
    (N : ℕ) (ts : List (EquationCode ι))
    (h : ∀ i < N, d i = f (c i)) (hs : ∀ t ∈ ts, ∀ u ∈ t, u.1 < N) :
    ts.map (decodeEquation d) = (ts.map (decodeEquation c)).map (MvPolynomial.map f) := by
  rw [← decodedTable c f ts]
  apply List.map_congr_left
  intro t ht
  exact decodeEquation_congr_support _ _ t (fun u hu => h _ (hs t ht u hu))

def prefixCoeff (c : ℕ → K) (d : ℕ → L) (f : K →+* L) (N i : ℕ) : L :=
  if i < N then f (c i) else d (i - N)

theorem prefixSurj (c : ℕ → K) (d : ℕ → L) (f : K →+* L) (N : ℕ)
    (hd : Function.Surjective d) : Function.Surjective (prefixCoeff c d f N) := by
  intro y
  obtain ⟨i,rfl⟩ := hd y
  exact ⟨N + i,by simp [prefixCoeff]⟩

#print axioms prefixTables
#print axioms prefixSurj
end Q473Plus.Effect.FiniteProof.Extend19
