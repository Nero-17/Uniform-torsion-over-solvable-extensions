import AtlasSection21MatricesEncode
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [Algebra K ℂ] {b c m r : ℕ}

omit [Algebra K ℂ] in
theorem partial19_relabel21 {d : ℕ} (g : Fin c → Fin d) (j : Fin b)
    (p : Formula K (Fin b ⊕ Fin c)) :
    partial19 j (p.relabel (Sum.map id g)) = (partial19 j p).relabel (Sum.map id g) := by
  unfold partial19
  induction p with
  | var i => cases i <;> rfl
  | coeff _ => rfl
  | add p q hp hq | sub p q hp hq | mul p q hp hq =>
    simp only [Formula.relabel,tangentFormula19,hp,hq]

theorem section_matrix_pass21 (R : Fin r → Type) [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] [∀ i, Algebra ℂ (R i)]
    (x : ∀ i, Fin b → R i) (full : ∀ i, Algebra.adjoin ℂ (Set.range (x i)) = ⊤)
    (z : Fin c → ℂ) (E : Fin r → List (Formula K (Fin b ⊕ Fin c)))
    (rel : ∀ i, relations (x i) ((E i).map (specializeGraphParameter z)))
    (f : Fin r → Fin m → Fin b)
    (δ : ∀ i, Fin m → Derivation ℂ (R i) (R i))
    (dual : ∀ i j k, δ i j (x i (f i k)) = if k=j then 1 else 0)
    (base : ∀ i, Module.Basis (Fin m) (R i) (KaehlerDifferential ℂ (R i)))
    (coord : ∀ i k, base i k = D ℂ (R i) (x i (f i k)))
    (gen : ∀ i, ∀ w : Fin b → R i, (∑ j, w j • D ℂ (R i) (x i j)) = 0 →
      w ∈ Submodule.span (R i) (Set.range (fun t : Fin (E i).length => fun j =>
        chartExpression (x i) (specializeGraphParameter z (partial19 j ((E i).get t)))))) :
    ∃ (d : ℕ) (u : Fin d → ℂ)
      (V : Fin r → Fin m → Fin b → Formula K (Fin b ⊕ Fin (c+d)))
      (W : Fin r → Fin b → Fin m → Formula K (Fin b ⊕ Fin (c+d))),
      let G := fun i => (E i).map (fun p => p.relabel (Sum.map id (Fin.castAdd d)))
      ∃ B : ∀ i, Fin b → Fin (G i).length → Formula K (Fin b ⊕ Fin (c+d)),
        Query.holds id (overlapConj 1 fun i => frameTest19 (G i) (f i) (V i) (B i) (W i))
          (Fin.append z u) := by
  classical
  let J := fun i (t : Fin (E i).length) j =>
    chartExpression (x i) (specializeGraphParameter z (partial19 j ((E i).get t)))
  choose a w hw using fun i => section_matrix_rows21 (x i) (f i) (J i) (base i) (coord i) (gen i)
  obtain ⟨d,u,V,B,W,left,hV,hB,hW⟩ := section_matrix_encode21 K R x full z
    (fun i => (E i).length) (fun i j k => δ i j (x i k)) a w
  let y := Fin.append z u
  let G := fun i => (E i).map (fun p => p.relabel (Sum.map id (Fin.castAdd d)))
  let e : ∀ i, Fin (G i).length ≃ Fin (E i).length := fun i => finCongr (List.length_map ..)
  refine ⟨d,u,V,W,(fun i j t => B i j (e i t)),?_⟩
  rw [overlapConj_base]
  intro i
  have eq : algebraMap ℂ ℂ ∘ y = y := by funext t; rfl
  change Query.holds id (frameTest19 (G i) (f i) (V i) (fun j t => B i j (e i t)) (W i)) y
  rw [← eq]
  refine frameTest19_of_matrix21 y _ _ _ _ _ (x i) (full i) ?_ (δ i) (dual i) (hV i) ?_
  · have old : y ∘ Fin.castAdd d = z := by funext j; simp [y]
    unfold G
    rw [specializeGraphParameter_relabel_list,old]
    exact rel i
  · intro ev j k
    have grad (t : Fin (G i).length) : ev (partial19 k ((G i).get t)) = J i (e i t) k := by
      have get : (G i).get t = ((E i).get (e i t)).relabel (Sum.map id (Fin.castAdd d)) := by
        simp [G,e,finCongr,List.get_eq_getElem]
      unfold ev
      rw [get,partial19_relabel21,left]
    have first : (∑ t, ev (B i j (e i t)) * ev (partial19 k ((G i).get t))) =
        ∑ t, a i j t * J i t k := by
      refine Fintype.sum_equiv (e i) _ _ ?_
      intro t
      exact congrArg₂ (· * ·) (hB i j (e i t)) (grad t)
    rw [first]
    have val (l : Fin m) : ev (W i j l) = w i j l := hW i j l
    simp only [val]
    exact hw i j k
#print axioms section_matrix_pass21
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
