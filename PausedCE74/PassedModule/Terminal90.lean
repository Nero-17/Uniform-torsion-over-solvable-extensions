import SamplesPrefixStop

namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open CategoryTheory AlgebraicGeometry
open scoped Classical

theorem Stage.terminalSuffixPool90 {K : Type} [Field K] {a : Ranked K} {n : ℕ}
    (s : Stage a n) (h : s.Valid)
    {b : Spec (CommRingCat.of K) ⟶ a.family.B} {k : ℕ}
    (points : Fin k ↪ a.family.points b) (hb : a.family.valid b)
    (avoid : ∀ z : Spec (CommRingCat.of K) ⟶ a.family.powers.W n,
      z ≫ a.family.powers.q n ≫ a.family.t = 𝟙 _ →
      z (IsLocalRing.closedPoint K) ∉ s.V n)
    (xs : List ℕ) (hlen : xs.length ≤ n)
    (good : a.family.powers.good s.V points xs.reverse) :
    ∃ (ys : List ℕ) (hi : ys.length < n), xs <+: ys ∧
      a.family.powers.good s.V points ys.reverse ∧
      (∀ x < k, ¬ a.family.powers.good s.V points (ys ++ [x]).reverse) ∧
      (s.actualLabels h (some (some ⟨ys.length, hi⟩))).family.occurs k ∧
      ∀ (D : Finset (Fin n)) (cost : Fin n → ℕ), ⟨ys.length, hi⟩ ∈ D →
        (∀ i ∈ D, xs.length ≤ i.val → ∀ m,
          (s.actualLabels h (some (some i))).family.occurs m → m ≤ cost i) →
        k ≤ cost ⟨ys.length, hi⟩ ∧
        cost ⟨ys.length, hi⟩ ≤ (D.filter (fun i => xs.length ≤ i.val)).sup cost ∧
        (D.filter (fun i => xs.length ≤ i.val)).sup cost ≤ D.sup cost ∧
        ∀ B : ℕ, D.sup cost ≤ max B (Finset.univ.sup cost) := by
  obtain ⟨ys,hi,hp,hg,stop,actual⟩ := s.prefixStop h points hb avoid xs hlen good
  refine ⟨ys,hi,hp,hg,stop,actual,?_⟩
  intro D cost mem fc
  have lower : xs.length ≤ ys.length := by
    obtain ⟨tail,he⟩ := hp
    rw [← he,List.length_append]
    omega
  refine ⟨fc ⟨ys.length,hi⟩ mem lower k actual,?_,?_,?_⟩
  · apply Finset.le_sup (f := cost)
    exact Finset.mem_filter.mpr ⟨mem,lower⟩
  · apply Finset.sup_le
    intro i hmem
    exact Finset.le_sup (f := cost) (Finset.mem_filter.mp hmem).1
  · intro B
    apply Finset.sup_le
    intro i _
    exact (Finset.le_sup (f := cost) (Finset.mem_univ i)).trans (le_max_right B _)

#print axioms Stage.terminalSuffixPool90
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
