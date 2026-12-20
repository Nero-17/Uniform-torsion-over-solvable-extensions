import AtlasSection21ModelExact
import AtlasSection22Seed
import AtlasSection22Code
namespace Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags
open Atlas Atlas.Query KaehlerDifferential
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
variable {K : Type} [Field K] [Algebra K ℂ] {b c m r : ℕ}
theorem section_combined23 (R : Fin r → Type) [∀ i, CommRing (R i)]
    [∀ i, IsDomain (R i)] [∀ i, Algebra ℂ (R i)]
    (x : ∀ i, Fin b → R i) (full : ∀ i, Algebra.adjoin ℂ (Set.range (x i)) = ⊤)
    (z : Fin c → ℂ) (E : Fin r → List (Formula K (Fin b ⊕ Fin c)))
    (rel : ∀ i, relations (x i) ((E i).map (specializeGraphParameter z)))
    (f : Fin r → Fin m → Fin b)
    (base : ∀ i, Module.Basis (Fin m) (R i) (KaehlerDifferential ℂ (R i)))
    (coord : ∀ i k, base i k = D ℂ (R i) (x i (f i k)))
    (P Q W : Fin r → Formula K (Fin b ⊕ Fin c))
    (unit : ∀ i, chartExpression (x i) (specializeGraphParameter z (Q i)) *
      chartExpression (x i) (specializeGraphParameter z (W i)) = 1)
    (nonzero : ∀ i, chartExpression (x i) (specializeGraphParameter z (P i)) ≠ 0)
    (i : Fin r) {F : Type} [Field F] [Algebra (R i) F] [IsFractionRing (R i) F]
    (T : Fin r → Matrix (Fin m) (Fin m) F) (p q h : Fin r → F)
    (e : ℕ) (cross : ∀ j, p j * h j * (T j).det ^ e * q i = p i * h i * q j) :
    ∃ (d : ℕ) (u : Fin d → ℂ) (n : ℕ) (v : Fin n → ℂ)
      (test : SectionTest21 K r b m (c+d+n)) (code : CrossCode22 K r b (c+d+n)),
      let w := Fin.append (Fin.append z u) v
      Query.holds id (code.query test) w ∧ Query.holds id test.query w ∧
      code.i = i ∧ code.e = e ∧ test.f = f ∧
      (∀ j, (test.E j).map (specializeGraphParameter w) = (E j).map (specializeGraphParameter z)) ∧
      (∀ j, specializeGraphParameter w (test.P j) = specializeGraphParameter z (P j)) ∧
      (∀ j, specializeGraphParameter w (test.Q j) = specializeGraphParameter z (Q j)) ∧
      (∀ j, specializeGraphParameter w (test.W j) = specializeGraphParameter z (W j)) ∧
      let ev := fun a : Formula K (Fin b ⊕ Fin (c+d+n)) =>
        algebraMap (R i) F (chartExpression (x i) (specializeGraphParameter w a))
      ∃ s : F, s ≠ 0 ∧ ev code.D = s ∧
        (∀ j, ev (code.P j) = p j * s) ∧
        (∀ j, ev (code.Q j) = q j * s) ∧
        (∀ j, ev (code.H j) = h j * s) ∧
        (∀ j, ev (code.T j) = (T j).det * s) := by
  obtain ⟨d,u,A,B,C,G,D₀,s,nz,keep,_,ap,aq,ah,at',hd,_⟩ :=
    section_seed22 (x i) (full i) z (E i) (rel i) T p q h e i cross
  let y := Fin.append z u
  let up := fun a : Formula K (Fin b ⊕ Fin c) => a.relabel (Sum.map id (Fin.castAdd d))
  let L := fun j => (E j).map up
  have first (j : Fin r) : (L j).map (specializeGraphParameter y) =
      (E j).map (specializeGraphParameter z) := by
    unfold L
    rw [List.map_map]
    exact List.map_congr_left (fun a _ => keep a)
  have rl (j : Fin r) : relations (x j) ((L j).map (specializeGraphParameter y)) := by
    rw [first]; exact rel j
  have un (j : Fin r) : chartExpression (x j) (specializeGraphParameter y (up (Q j))) *
      chartExpression (x j) (specializeGraphParameter y (up (W j))) = 1 := by
    unfold up y
    rw [keep,keep]; exact unit j
  have nn (j : Fin r) : chartExpression (x j) (specializeGraphParameter y (up (P j))) ≠ 0 := by
    unfold up y
    rw [keep]; exact nonzero j
  obtain ⟨n,v,w,test,rfl,he,hp,hq,hw,hf,pass⟩ :=
    section_model_exact21 R x full y L rl f base coord (up ∘ P) (up ∘ Q) (up ∘ W) un nn
  let w := Fin.append y v
  let lift := fun a : Formula K (Fin b ⊕ Fin (c+d)) => a.relabel (Sum.map id (Fin.castAdd n))
  let code : CrossCode22 K r b (c+d+n) := ⟨i,e,lift ∘ A,lift ∘ B,lift ∘ C,lift ∘ G,lift D₀⟩
  have keep' (a : Formula K (Fin b ⊕ Fin (c+d))) :
      specializeGraphParameter w (lift a) = specializeGraphParameter y a := by
    have left : w ∘ Fin.castAdd n = y := by funext j; simp [w]
    unfold lift
    rw [specializeGraphParameter_relabel,left]
  have last (j : Fin r) : (test.E j).map (specializeGraphParameter w) =
      (E j).map (specializeGraphParameter z) := by
    rw [he, ← first j]
    change ((L j).map lift).map _ = _
    rw [List.map_map]
    exact List.map_congr_left (fun a _ => keep' a)
  have lastrel : relations (x i) ((test.E i).map (specializeGraphParameter w)) := by
    rw [last]; exact rel i
  have self : algebraMap ℂ ℂ ∘ w = w := by funext j; simp
  refine ⟨d,u,n,v,test,code,?_,pass,rfl,rfl,hf,last,?_,?_,?_,?_⟩
  · change Query.holds id (crossFamily22 (test.E i) (lift ∘ A) (lift ∘ B) (lift ∘ C)
      (lift ∘ G) (lift D₀) e i) w
    rw [← self]
    refine (crossFamily22_iff (Ω := ℂ) w (test.E i) (lift ∘ A) (lift ∘ B) (lift ∘ C)
      (lift ∘ G) (lift D₀) e i (x i) (full i) lastrel (algebraMap (R i) F)
      (IsFractionRing.injective (R i) F) p q h (fun j => (T j).det) s nz ?_ ?_ ?_ ?_ ?_).mpr cross
    · intro j; rw [Function.comp_apply, keep']; exact ap j
    · intro j; rw [Function.comp_apply, keep']; exact aq j
    · intro j; rw [Function.comp_apply, keep']; exact ah j
    · intro j; rw [Function.comp_apply, keep']; exact at' j
    · rw [keep']; exact hd
  · intro j; rw [hp]; exact (keep' (up (P j))).trans (keep (P j))
  · intro j; rw [hq]; exact (keep' (up (Q j))).trans (keep (Q j))
  · intro j; rw [hw]; exact (keep' (up (W j))).trans (keep (W j))

  · have preserve (a : Formula K (Fin b ⊕ Fin (c+d))) :=
      congrArg (fun q => algebraMap (R i) F (chartExpression (x i) q)) (keep' a)
    exact ⟨s,nz,(preserve D₀).trans hd,fun j => (preserve (A j)).trans (ap j),
      fun j => (preserve (B j)).trans (aq j),fun j => (preserve (C j)).trans (ah j),
      fun j => (preserve (G j)).trans (at' j)⟩

#print axioms section_combined23
end Q473Plus.Effect.Payload.GeometricFamily.Ranked.ChildTags

