import s03_782_factor

namespace Q473.CE74.PairStab782
open Q473.Blocks782 Q473.CE74.Factor782

variable {K : Type*} [Field K]

def e₁ : V K := (1,0,0,0)
def e₂ : V K := (0,1,0,0)
def e₃ : V K := (0,0,1,0)
def e₄ : V K := (0,0,0,1)

lemma coords (g : symp K) (a : g.val e₁ = e₁) (b : g.val e₃ = e₃)
    (x : V K) : (g.val x).1 = x.1 ∧ (g.val x).2.2.1 = x.2.2.1 := by
  have h := g.property e₁ x
  have k := g.property e₃ x
  rw [a] at h
  rw [b] at k
  simp [B, e₁, e₃] at h k
  exact ⟨k, h⟩

lemma cancel_left {u g : symp K} (hu : u ∈ generated K)
    (h : u * g ∈ generated K) : g ∈ generated K := by
  simpa only [inv_mul_cancel_left] using (generated K).mul_mem ((generated K).inv_mem hu) h

lemma four (g : symp K) (a : g.val e₁ = e₁) (b : g.val e₃ = e₃)
    (c : g.val e₂ = e₂) (d : g.val e₄ = e₄) : g = 1 := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change g.val x = x
  have h := g.property e₂ x
  have k := g.property e₄ x
  rw [c] at h
  rw [d] at k
  simp [B, e₂, e₄] at h k
  obtain ⟨l,r⟩ := coords g a b x
  exact Prod.ext l (Prod.ext k (Prod.ext r h))

lemma three (g : symp K) (a : g.val e₁ = e₁) (b : g.val e₃ = e₃)
    (c : g.val e₂ = e₂) : g ∈ generated K := by
  obtain ⟨l,r⟩ := coords g a b e₄
  have s := g.property e₂ e₄
  rw [c] at s
  simp [B, e₂, e₄] at s
  let q := (g.val e₄).2.1
  have form : g.val e₄ = (0,q,0,1) := Prod.ext l (Prod.ext rfl (Prod.ext r s))
  let u := tr e₂ (-q)
  apply cancel_left (u := u) (tr_mem _ _)
  suffices eq : u * g = 1 by rw [eq]; exact (generated K).one_mem
  apply four
  · change Move782.T e₂ (-q) (g.val e₁) = e₁
    rw [a]
    simp [Move782.T, Move782.B, e₁, e₂]
  · change Move782.T e₂ (-q) (g.val e₃) = e₃
    rw [b]
    simp [Move782.T, Move782.B, e₃, e₂]
  · change Move782.T e₂ (-q) (g.val e₂) = e₂
    rw [c]
    simp [Move782.T, Move782.self]
  · change Move782.T e₂ (-q) (g.val e₄) = e₄
    rw [form]
    ext <;> simp [Move782.T, Move782.B, e₂, e₄]

lemma direct (g : symp K) (a : g.val e₁ = e₁) (b : g.val e₃ = e₃)
    (s : (g.val e₂).2.2.2 ≠ 0) : g ∈ generated K := by
  obtain ⟨l,r⟩ := coords g a b e₂
  have l0 : (g.val e₂).1 = 0 := l
  have r0 : (g.val e₂).2.2.1 = 0 := r
  have nz : Move782.B e₂ (g.val e₂) ≠ 0 := by
    simpa [Move782.B, e₂] using s
  let v := e₂ - g.val e₂
  let z := (Move782.B e₂ (g.val e₂))⁻¹
  apply cancel_left (u := tr v z) (tr_mem _ _)
  apply three
  · change Move782.T v z (g.val e₁) = e₁
    rw [a]
    have hz : Move782.B v e₁ = 0 := by
      change (0 - (g.val e₂).1) * 0 + (1 - (g.val e₂).2.1) * 0 -
        (0 - (g.val e₂).2.2.1) * 1 - (0 - (g.val e₂).2.2.2) * 0 = 0
      simp [r0]
    simp [Move782.T, hz]
  · change Move782.T v z (g.val e₃) = e₃
    rw [b]
    have hz : Move782.B v e₃ = 0 := by
      change (0 - (g.val e₂).1) * 1 + (1 - (g.val e₂).2.1) * 0 -
        (0 - (g.val e₂).2.2.1) * 0 - (0 - (g.val e₂).2.2.2) * 0 = 0
      simp [l0]
    simp [Move782.T, hz]
  · exact Move782.step (g.val e₂) e₂ nz

theorem pair_stab (g : symp K) (a : g.val (1,0,0,0) = (1,0,0,0))
    (b : g.val (0,0,1,0) = (0,0,1,0)) : g ∈ generated K := by
  change g.val e₁ = e₁ at a
  change g.val e₃ = e₃ at b
  by_cases s : (g.val e₂).2.2.2 = 0
  · obtain ⟨l,r⟩ := coords g a b e₂
    have q : (g.val e₂).2.1 ≠ 0 := by
      intro h
      have zero : g.val e₂ = (0,0,0,0) := Prod.ext l (Prod.ext h (Prod.ext r s))
      have he := g.property e₂ e₄
      rw [zero] at he
      simp [B, e₂, e₄] at he
    apply cancel_left (u := tr e₄ (1 : K)) (tr_mem _ _)
    apply direct
    · change Move782.T e₄ 1 (g.val e₁) = e₁
      rw [a]
      simp [Move782.T, Move782.B, e₄, e₁]
    · change Move782.T e₄ 1 (g.val e₃) = e₃
      rw [b]
      simp [Move782.T, Move782.B, e₄, e₃]
    · change (Move782.T e₄ 1 (g.val e₂)).2.2.2 ≠ 0
      simp [Move782.T, Move782.B, e₄, s, q]
  · exact direct g a b s

end Q473.CE74.PairStab782
