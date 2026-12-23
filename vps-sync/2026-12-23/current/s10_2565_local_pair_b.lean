import Mathlib
namespace Q473.CE74.Twist2565
variable {D : Type*} [AddCommGroup D]

theorem twist_identity (H qL E : D) {q m j : ℕ} (h : q ∣ m) (hj : j < m) :
    (m/q) • (q • H - qL) + (m-j) • H + j • (H + E) =
      m • (2 • H) - (m/q) • qL + j • E := by
  have hq : (m/q) • (q • H) = m • H := by rw [← mul_smul, Nat.div_mul_cancel h]
  have hm : (m-j) • H + j • H = m • H := by rw [← add_smul, Nat.sub_add_cancel hj.le]
  rw [smul_sub, hq, smul_add, two_smul, smul_add]
  rw [add_assoc (_ - _) _ (_ + _), ← add_assoc ((m-j) • H), hm]
  abel

open CategoryTheory
variable {C : Type*} [Category C] [MonoidalCategory C]
open scoped MonoidalCategory

noncomputable def twist_iso (L : D → C) (tensor : ∀ a b, L a ⊗ L b ≅ L (a+b))
    (H qL E : D) {q m j : ℕ} (h : q ∣ m) (hj : j < m) :
    (L ((m/q) • (q • H - qL)) ⊗ L ((m-j) • H)) ⊗ L (j • (H + E)) ≅
      L (m • (2 • H) - (m/q) • qL + j • E) :=
  (MonoidalCategory.tensorIso (tensor _ _) (Iso.refl _)) ≪≫ tensor _ _ ≪≫
    eqToIso (congrArg L (twist_identity H qL E h hj))

theorem generated_from_base {X : Type*} (S : D → Type*) (unitAt : ∀ d, S d → X → Prop)
    (one : S 0) (hone : ∀ x, unitAt 0 one x)
    (mul : ∀ a b, S a → S b → S (a+b))
    (hmul : ∀ a b s t x, unitAt a s x → unitAt b t x → unitAt (a+b) (mul a b s t) x)
    (H qL E : D) {q m j : ℕ} (h : q ∣ m) (hj : j < m)
    (ha : ∀ x, ∃ s, unitAt (q • H - qL) s x)
    (hb : ∀ x, ∃ s, unitAt H s x)
    (hc : ∀ x, ∃ s, unitAt (H+E) s x)
    {Y : Type*} (g : Y → X) (y : Y) :
    ∃ s, unitAt (m • (2 • H) - (m/q) • qL + j • E) s (g y) := by
  have pow (a : D) (s : S a) (hs : unitAt a s (g y)) (n : ℕ) :
      ∃ t, unitAt (n • a) t (g y) := by
    induction n with
    | zero => rw [zero_smul]; exact ⟨one, hone _⟩
    | succ n ih =>
      rw [succ_nsmul]
      obtain ⟨t, ht⟩ := ih
      exact ⟨_, hmul _ _ t s _ ht hs⟩
  rw [← twist_identity H qL E h hj]
  obtain ⟨a, ha'⟩ := ha (g y)
  obtain ⟨b, hb'⟩ := hb (g y)
  obtain ⟨c, hc'⟩ := hc (g y)
  obtain ⟨s, hs⟩ := pow _ a ha' (m/q)
  obtain ⟨t, ht⟩ := pow _ b hb' (m-j)
  obtain ⟨u, hu⟩ := pow _ c hc' j
  exact ⟨_, hmul _ _ _ u _ (hmul _ _ s t _ hs ht) hu⟩
end Q473.CE74.Twist2565