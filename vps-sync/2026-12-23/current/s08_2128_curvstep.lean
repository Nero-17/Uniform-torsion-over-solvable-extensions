import s08_2128_conditional

namespace Q473Plus.S08.Curvature2128

variable {L : Type*} [LieRing L]

abbrev Triple (L : Type*) := L × L × L

def G (V : ℤ → AddSubgroup L) (n : ℤ) (u : Triple L) : Prop :=
  u.1 ∈ V n ∧ u.2.1 ∈ V n ∧ u.2.2 ∈ V n

def R (u : Triple L) : Triple L :=
  (⁅u.1, u.2.1⁆ - u.2.2, ⁅u.2.1, u.2.2⁆ - 2 • u.2.1,
    ⁅u.2.2, u.1⁆ - 2 • u.1)

def D (u v : Triple L) : Triple L :=
  (⁅v.1, u.2.1⁆ + ⁅u.1, v.2.1⁆ - v.2.2,
   ⁅v.2.1, u.2.2⁆ + ⁅u.2.1, v.2.2⁆ - 2 • v.2.1,
   ⁅v.2.2, u.1⁆ + ⁅u.2.2, v.1⁆ - 2 • v.1)

def E (u v : Triple L) : L :=
  ⁅u.2.2, v.1⁆ + ⁅u.1, v.2.1⁆ + ⁅u.2.1, v.2.2⁆

def B (v : Triple L) : Triple L :=
  (⁅v.1, v.2.1⁆, ⁅v.2.1, v.2.2⁆, ⁅v.2.2, v.1⁆)

theorem step (V : ℤ → AddSubgroup L) (anti : Antitone V)
    (br : ∀ i j : ℤ, ∀ x ∈ V i, ∀ y ∈ V j, ⁅x, y⁆ ∈ V (i + j))
    (u : Triple L) (P : Triple L →+ Triple L) (Q : L →+ Triple L)
    (r s : ℤ) (hs : 1 ≤ s) (hr : 10 * s ≤ r)
    (res : G V r (R u))
    (pBound : ∀ n y, G V n y → G V (n - s) (P y))
    (hom : ∀ n y, G V n y → G V (n + 4 * s) (D u (P y) + Q (E u y) - y)) :
    G V (r - s) (P (R u)) ∧ G V (r + 4 * s) (R (u - P (R u))) := by
  have bianchi : E u (R u) = 0 := by
    calc
      _ = ⁅u.2.2, ⁅u.1, u.2.1⁆⁆ + ⁅u.1, ⁅u.2.1, u.2.2⁆⁆ +
          ⁅u.2.1, ⁅u.2.2, u.1⁆⁆ := by
        simp only [E, R, lie_sub, lie_self, two_smul, lie_add]
        rw [← lie_skew u.2.1 u.1]
        abel
      _ = 0 := lie_jacobi _ _ _
  have expand (v : Triple L) : R (u - v) = R u - D u v + B v := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [R, D, B, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        sub_lie, lie_sub, two_smul] <;> abel
  have quad (n : ℤ) (v : Triple L) (hv : G V n v) : G V (2 * n) (B v) := by
    rw [two_mul]
    exact ⟨br n n _ hv.1 _ hv.2.1, br n n _ hv.2.1 _ hv.2.2,
      br n n _ hv.2.2 _ hv.1⟩
  have mono (m n : ℤ) (v : Triple L) (h : m ≤ n) (hv : G V n v) : G V m v :=
    ⟨anti h hv.1, anti h hv.2.1, anti h hv.2.2⟩
  have neg (n : ℤ) (v : Triple L) (hv : G V n v) : G V n (-v) :=
    ⟨(V n).neg_mem hv.1, (V n).neg_mem hv.2.1, (V n).neg_mem hv.2.2⟩
  have add (n : ℤ) (v w : Triple L) (hv : G V n v) (hw : G V n w) :
      G V n (v + w) :=
    ⟨(V n).add_mem hv.1 hw.1, (V n).add_mem hv.2.1 hw.2.1,
      (V n).add_mem hv.2.2 hw.2.2⟩
  obtain ⟨hp, _, hnew⟩ := Q473Plus.S08.conditional2128 R P (D u) (E u) Q B
    (G V) (G V) u r s hs hr res bianchi expand pBound hom quad mono neg add
  exact ⟨hp, hnew⟩

#print axioms Q473Plus.S08.Curvature2128.step
end Q473Plus.S08.Curvature2128
