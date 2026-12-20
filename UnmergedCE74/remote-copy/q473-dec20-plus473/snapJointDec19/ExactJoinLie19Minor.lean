import Q473Plus.Lie.Expression

namespace Q473Plus.Lie.Greenberg

variable {A X : Type} [CommRing A] [DecidableEq A] {p : ℕ} [Fact p.Prime]

theorem expression_kill (v : A →+* ℤ_[p]) (G : Finset A)
    (hz : ∀ g ∈ G, v g = 0) (u : Expression A) : v (u.value G) = 0 := by
  induction u with
  | zero => exact map_zero _
  | entry a =>
    rw [Expression.value]
    split
    · exact hz _ (by assumption)
    · exact map_zero _
  | plus a b ha hb => rw [Expression.value,map_add,ha,hb,add_zero]
  | scale a u hu => rw [Expression.value,map_mul,hu,mul_zero]

theorem minor_lift (ev : X → A →+* ℤ_[p]) (near : ℕ → X → X → Prop)
    (weak : ∀ {n m x y}, n ≤ m → near m x y → near n x y)
    (F G : Finset A) (sub : G ⊆ F) (q J : A)
    (preserve : ∀ n x y, near n x y → (p : ℤ_[p])^n ∣ ev x q - ev y q)
    (identities : ∀ a ∈ F, ∃ u : Expression A, u.value G = q*a)
    (hensel : ∀ (k n : ℕ) (x : X), 2*n ≤ k → (¬ (p : ℤ_[p])^n ∣ ev x J) →
      (∀ a ∈ G, (p : ℤ_[p])^k ∣ ev x a) →
      ∃ y, near (k-n) x y ∧ ∀ a ∈ G, ev y a = 0)
    (s : ℕ) (x : X) (hx : ∀ a ∈ F, (p : ℤ_[p])^(12*s) ∣ ev x a)
    (h : ¬ (p : ℤ_[p])^s ∣ ev x (q*J)) :
    ∃ y, near s x y ∧ ∀ a ∈ F, ev y a = 0 := by
  rw [map_mul] at h
  have hJ : ¬ (p : ℤ_[p])^s ∣ ev x J := fun hd => h (dvd_mul_of_dvd_right hd _)
  obtain ⟨y,hy,hz⟩ := hensel (12*s) s x (by omega) hJ (fun a ha => hx a (sub ha))
  have close : near s x y := weak (by omega) hy
  have hn : ev y q ≠ 0 := by
    intro he
    have hd := preserve s x y close
    rw [he,sub_zero] at hd
    exact h (dvd_mul_of_dvd_left hd _)
  refine ⟨y,close,?_⟩
  intro a ha
  obtain ⟨u,hu⟩ := identities a ha
  have hk := expression_kill (ev y) G hz u
  rw [hu,map_mul] at hk
  exact (mul_eq_zero.mp hk).resolve_left hn

end Q473Plus.Lie.Greenberg
