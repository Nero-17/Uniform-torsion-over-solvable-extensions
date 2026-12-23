import Mathlib

namespace Q473.CE74.Transport2775

variable {G P : Type*} [Group G] [Group P]

def descend {H K : Subgroup G} (h : H ≤ K) : G ⧸ H → G ⧸ K :=
  Quotient.lift (fun g : G => (g : G ⧸ K)) (by
    intro x y r
    have e : (x : G ⧸ H) = (y : G ⧸ H) := Quotient.sound r
    exact QuotientGroup.eq.mpr (h (QuotientGroup.eq.mp e)))

variable (q : G →* P) (H : Subgroup G)

theorem pullback (hk : q.ker ≤ H) : (H.map q).comap q = H := by
  ext x
  change q x ∈ H.map q ↔ x ∈ H
  constructor
  · rintro ⟨y, hy, he⟩
    have hm : y⁻¹ * x ∈ q.ker := by
      change q (y⁻¹ * x) = 1
      rw [map_mul, map_inv, he, inv_mul_cancel]
    simpa using H.mul_mem hy (hk hm)
  · exact fun hx => ⟨x, hx, rfl⟩

theorem same (hk : q.ker ≤ H) (x y : G) :
    (q x : P ⧸ H.map q) = (q y : P ⧸ H.map q) ↔
      (x : G ⧸ H) = (y : G ⧸ H) := by
  rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul]
  change x⁻¹ * y ∈ (H.map q).comap q ↔ _
  rw [pullback q H hk]

noncomputable def transport (hq : Function.Surjective q) (hk : q.ker ≤ H) :
    (G ⧸ H) ≃ (P ⧸ H.map q) := by
  let f : G ⧸ H → P ⧸ H.map q :=
    Quotient.lift (fun x : G => (q x : P ⧸ H.map q)) (by
      intro x y r
      exact (same q H hk x y).mpr (Quotient.sound r))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    exact (same q H hk x y).mp
  · intro b
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨(x : G ⧸ H), rfl⟩

theorem tower {I : Type*} [Preorder I] (L : I → Subgroup G)
    (hd : Antitone L) (hq : Function.Surjective q) (hk : ∀ i, q.ker ≤ L i) :
    ∃ E : ∀ i, (G ⧸ L i) ≃ (P ⧸ (L i).map q),
      (∀ i (g : G), E i (g : G ⧸ L i) = (q g : P ⧸ (L i).map q)) ∧
      (∀ i, E i ((1 : G) : G ⧸ L i) = ((1 : P) : P ⧸ (L i).map q)) ∧
      (∀ i (g : G) (x : G ⧸ L i), E i (g • x) = q g • E i x) ∧
      ∀ i j (h : i ≤ j) (x : G ⧸ L j),
        E i (descend (hd h) x) =
          descend (Subgroup.map_mono (hd h)) (E j x) := by
  refine ⟨fun i => transport q (L i) hq (hk i), fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i
    change (q 1 : P ⧸ (L i).map q) = _
    rw [map_one]
  · intro i g x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    change (q (g * y) : P ⧸ (L i).map q) = ((q g * q y : P) : P ⧸ (L i).map q)
    rw [map_mul]
  · intro i j h x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    rfl

end Q473.CE74.Transport2775
