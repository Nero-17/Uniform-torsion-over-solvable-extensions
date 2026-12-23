import Mathlib

namespace Q473.IsogenyD3

-- A is the type of varieties, K the type of finite extensions, G the
-- absolute Galois group and H the adelic product. All actions are indexed
-- by the original variety, including after restriction of the base field.
structure Geometry (A G H : Type*) where
  dim : A → ℕ
  principal : A → Prop
  rho : A → G → H
  invTranspose : H ≃ H
  commutesOpen : A → Prop
  integerEnds : A → Prop
  simple : A → Prop
  lstx : ∀ n : ℕ, 2 < n → ∃ a, dim a = n ∧ principal a ∧ Function.Surjective (rho a)
  comparison : ∀ a, principal a → Function.Surjective (rho a) → commutesOpen a
  transvections : ∀ a, commutesOpen a → Function.Surjective (rho a) → integerEnds a
  poincare : ∀ a, integerEnds a → simple a

variable {A G H K J : Type*} (D : Geometry A G H)

def dual (a : A) (g : G) := D.invTranspose (D.rho a g)

def Base (n : ℕ) (a : A) : Prop :=
  D.dim a = n ∧ D.principal a ∧ Function.Surjective (dual D a) ∧
  D.integerEnds a ∧ D.simple a

theorem prefix568 (n : ℕ) (hn : 2 < n) : ∃ a, Base D n a := by
  obtain ⟨a, ha, hp, hs⟩ := D.lstx n hn
  have he := D.transvections a (D.comparison a hp hs) hs
  refine ⟨a, ha, hp, ?_, he, D.poincare a he⟩
  intro y
  obtain ⟨g, hg⟩ := hs (D.invTranspose.symm y)
  exact ⟨g, by simp [dual, hg]⟩

structure LocalData (D : Geometry A G H) (K J : Type*) (p : ℕ) where
  coord : H → J
  onto : Function.Surjective coord
  U : Set J
  openU : Prop
  subgroup : K → Set G
  fixed : K → A → ℕ → ℕ → Set ℕ
  fixedField : ∀ a, openU → Function.Surjective (dual D a) →
    ∃ k, subgroup k = (coord ∘ dual D a) ⁻¹' U
  away574 : ∀ a k, 2 < D.dim a → Function.Surjective (dual D a) →
    subgroup k = (coord ∘ dual D a) ⁻¹' U →
    ∀ h ℓ : ℕ, Nat.Prime ℓ → ℓ ≠ p → fixed k a h ℓ = {0}

variable {p n : ℕ} (L : LocalData D K J p)

def Restricted (a : A) (k : K) : Prop :=
  L.subgroup k = (L.coord ∘ dual D a) ⁻¹' L.U ∧
  (L.coord ∘ dual D a) '' L.subgroup k = L.U ∧
  ∀ h ℓ : ℕ, Nat.Prime ℓ → ℓ ≠ p → L.fixed k a h ℓ = {0}

theorem extend574 (hn : 2 < n) (ho : L.openU) {a : A} (ha : Base D n a) :
    ∃ k, Restricted D L a k := by
  obtain ⟨hd, _, hs, _, _⟩ := ha
  obtain ⟨k, hk⟩ := L.fixedField a ho hs
  refine ⟨k, hk, ?_, L.away574 a k (hd.symm ▸ hn) hs hk⟩
  rw [hk]
  exact Set.image_preimage_eq _ (L.onto.comp hs)

theorem prefix574 (hn : 2 < n) (ho : L.openU) :
    ∃ a k, Base D n a ∧ Restricted D L a k := by
  obtain ⟨a, ha⟩ := prefix568 D n hn
  obtain ⟨k, hk⟩ := extend574 D L hn ho ha
  exact ⟨a, k, ha, hk⟩

-- The two lattice labels are false for T₀ and true for L.
structure QuotientData (L : LocalData D K J p) (n r u : ℕ) (w : ℕ → ℕ) where
  stable : Prop
  stability537 : 30*n ≤ r → r % n = u % n → stable
  lattice : K → A → Bool → Prop
  awayEqual : K → A → A → Prop
  iso : K → A → A → ℕ → Prop
  reverseComposite : K → A → A → Prop
  quotient579 : ∀ a k, Base D n a → Restricted D L a k → stable →
    ∃ b, ∃ e : ℕ, iso k a b (p^e) ∧ reverseComposite k a b ∧
      lattice k a false ∧ lattice k b true ∧ awayEqual k a b
  transport : ∀ k a b (e : ℕ), iso k a b (p^e) → reverseComposite k a b →
    D.integerEnds a → D.simple a → D.dim b = D.dim a ∧ D.integerEnds b ∧ D.simple b
  length : Bool → ℕ → ℕ
  indices558 : 30*n ≤ r → r % n = u % n → ∀ h,
    length true h = 2*(r*2^h) - (2*n-2) + w h ∧ length false h = 2*(r*2^h)
  torsion : K → A → ℕ → ℕ
  duality : ∀ k a b, Restricted D L a k → awayEqual k a b →
    lattice k a false → lattice k b true → ∀ h,
    torsion k b h = p ^ length true h ∧ torsion k a h = p ^ length false h

theorem prefix584 {r u : ℕ} {w : ℕ → ℕ} (Q : QuotientData D L n r u w)
    (hn : 2 < n) (ho : L.openU) (hr : 30*n ≤ r) (hu : r % n = u % n) :
    ∃ a k b, ∃ e : ℕ, Base D n a ∧ Restricted D L a k ∧ Q.iso k a b (p^e) ∧
      Q.reverseComposite k a b ∧ Q.lattice k a false ∧ Q.lattice k b true ∧
      Q.awayEqual k a b ∧ D.dim b = n ∧ D.integerEnds b ∧ D.simple b ∧
      ∀ h, Q.torsion k b h = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Q.torsion k a h = p ^ (2*r*2^h) := by
  obtain ⟨a, k, ha, hk⟩ := prefix574 D L hn ho
  obtain ⟨b, e, hi, hc, ht, hl, he⟩ :=
    Q.quotient579 a k ha hk (Q.stability537 hr hu)
  obtain ⟨hd, hend, hs⟩ := Q.transport k a b e hi hc ha.2.2.2.1 ha.2.2.2.2
  refine ⟨a, k, b, e, ha, hk, hi, hc, ht, hl, he, hd.trans ha.1, hend, hs, ?_⟩
  intro h
  obtain ⟨hb, ho'⟩ := Q.duality k a b hk he ht hl h
  obtain ⟨hl', ht'⟩ := Q.indices558 hr hu h
  simp [hb, ho', hl', ht', Nat.mul_assoc]

end Q473.IsogenyD3
