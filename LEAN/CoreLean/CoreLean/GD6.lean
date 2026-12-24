module

public import CoreLean.GD5

@[expose] public section

/-! # `lem:g-walks`: the family (G9)

BALABAN_CORE.tex, proof of `lem:g-walks`, (G9) (l. 9981): `T_3 = ℬ_□ · G'_ω · 𝒵^u_□`. Given the family of `ℬ_□` (terms of
one cube, `0`-forms), a family of `0`-forms (the walks of `πG_a`), and the family of `𝒵^u_□` (terms of one cube, from
sources), the diagonal products form a family with the constants of `prod_diag_G` (`n = 2`), which is an expansion of
`Σ_□ ℬ_□A𝒵^u_□` wherever the middle family is an expansion of `A`.
* `chainComp_two_const`, `s5_family`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge WalkLocal PartitionUnity SmallFieldBlocks
open scoped Classical

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
/-- **Two factors of `0`-forms without restrictions.** -/
lemma chainComp_two_const (K : Fin 2 → (Fine → Mat) →L[ℂ] (Fine → Mat)) :
    chainComp 2 (fun _ => Fine → Mat) (restA (fun _ => restCLM S N) fun _ => none) K = (K 0).comp (K 1) := by
  ext f x
  rfl

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- The indices of `s5_family`: the diagonal tuples of the factors with `𝒢_□` attached. -/
abbrev s5Idx {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q IA : Type} (ωB : Q → RWalk hD RW) (ωA : IA → RWalk hD RW) (ωZ : Q → RWalk hD RW) : Type :=
  PdgIdx (by norm_num) (tup2 ωB ωA) (tup2 (fun x : Q => some x) (fun _ : IA => (none : Option Q))) 0 (fun x : Q => x) ωZ

/-- **The walks of `s5_family`.** -/
abbrev s5W {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q IA : Type} (ωB : Q → RWalk hD RW) (ωA : IA → RWalk hD RW) (ωZ : Q → RWalk hD RW) :
    s5Idx ωB ωA ωZ → RWalk hD RW :=
  pdgW (by norm_num) (tup2 ωB ωA) (tup2 (fun x : Q => some x) (fun _ : IA => (none : Option Q))) 0 (fun x : Q => x) ωZ

/-- **The terms of `s5_family`.** -/
abbrev s5K {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {Q IA : Type} {ωB : Q → RWalk hD RW} {ωA : IA → RWalk hD RW} {ωZ : Q → RWalk hD RW} 
    (KB : Q → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) (KA : IA → Quad S N → (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ))
    (KZ : Q → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)) :
    s5Idx ωB ωA ωZ → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ]
      (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  pdgK (fun _ _ => none) (tup2 KB KA) KZ

/-- **(G9)**: the diagonal products `ℬ_□ · A_ω · 𝒵^u_□`. -/
theorem s5_family (G : GaugeGroup N) (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) (h28 : 28 ≤ S.L)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {δ Sc : ℝ} (hδ : 0 < δ) (hSc : 0 ≤ Sc)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hlog : 4 * Sc * Real.log S.L ≤ δ / 4 * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr2 : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr4 : (S.toContSeq).r1 (1 / 4) (δ / 4) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)) {Q IA : Type} [Fintype Q]
    {ωB : Q → RWalk hD RW} {bB : Q → ℝ} {KB : Q → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {BB : ℝ} {pB : ℤ}
    (hB : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 BB pB δ ωB bB KB)
    {ωA : IA → RWalk hD RW} {bA : IA → ℝ} {KA : IA → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat)} {BA : ℝ} {pA : ℤ}
    (hA : IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 BA pA δ ωA bA KA)
    {ωZ : Q → RWalk hD RW} {bZ : Q → ℝ} {KZ : Q → Quad S N → Forms →L[ℂ] (Fine → Mat)} {BZ : ℝ} {pZ : ℤ}
    (hZ : IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔 BZ pZ δ ωZ bZ KZ)
    (hpA : |((pA : ℤ) : ℝ)| ≤ Sc) (hpZ : |((pZ : ℤ) : ℝ)| ≤ Sc) :
    (∃ b' : s5Idx ωB ωA ωZ → ℝ,
        IsWalkFamily G (sourceKind1 (N := N) (S := S)) sourceKind 𝔔
          ((S.toContSeq).c1 (1 / 4) (δ / 2) * (S.L : ℝ) ^ Sc * countN2 S.L RW *
            ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ Sc * countN2 S.L RW * (BB * BA) * BZ))
          (pB + pA + pZ) (δ / 2 / 2) (s5W ωB ωA ωZ) b' (s5K  KB KA KZ)) ∧
      ∀ (Φ : Quad S N) (Aop : (Fine → Mat) →L[ℂ] (Fine → Mat)), Admissible hD RW 𝔔 Set.univ Φ →
        IsWalkExpansion KA Φ Aop →
        IsWalkExpansion (s5K (ωB := ωB) (ωA := ωA) (ωZ := ωZ)  KB KA KZ) Φ (∑ q, (KB q Φ).comp (Aop.comp (KZ q Φ))) := by
  let I : Fin 2 → Type := ![Q, IA]
  let ω : (i : Fin 2) → I i → RWalk hD RW := tup2 ωB ωA
  let b : (i : Fin 2) → I i → ℝ := fun i => match i with
    | 0 => bB
    | 1 => bA
  let K : (i : Fin 2) → I i → Quad S N → (Fine → Mat) →L[ℂ] (Fine → Mat) := tup2 KB KA
  let loc : (i : Fin 2) → I i → Option Q := tup2 (fun x : Q => some x) (fun _ : IA => (none : Option Q))
  have hfam : ∀ i : Fin 2, IsWalkFamily G (sourceKind (N := N) (S := S)) sourceKind 𝔔 (![BB, BA] i)
      (![pB, pA] i) δ (ω i) (b i) (K i) := by
    intro i
    fin_cases i
    exacts [hB, hA]
  have hp : ∀ i : Fin 2, 1 ≤ i.1 →
      |((∑ j ∈ Finset.univ.filter (fun j : Fin 2 => i ≤ j), ![pB, pA] j : ℤ) : ℝ)| ≤ Sc := by
    intro i hi
    fin_cases i
    · simp at hi
    · have : (Finset.univ.filter (fun j : Fin 2 => (1 : Fin 2) ≤ j)) = {1} := by decide
      simp only [Fin.mk_one, this, Finset.sum_singleton]
      simpa using hpA
  obtain ⟨⟨b', hF⟩, -, hE⟩ := prod_diag_G G hD RW h28 hsep 2 le_rfl hδ hSc hr1 hlog hr2 hr4 𝔔
    ![BB, BA] ![pB, pA] ω b K hfam hp loc 0 (fun x => x) (fun _ => rfl) (fun _ _ => none) hZ hpZ
  refine ⟨⟨b', hF.recast ?_ ?_ (fun _ => rfl) (fun _ _ => rfl)⟩, fun Φ Aop hΦ hAx => ?_⟩
  · simp [Fin.prod_univ_two]
  · simp [Fin.sum_univ_two]
  · let Kop : Q → Fin 2 → (Fine → Mat) →L[ℂ] (Fine → Mat) := fun q i => match i with
      | 0 => KB q Φ
      | 1 => Aop
    have hK : ∀ q (i : Fin 2), IsWalkExpansion (fun x Φ => if loc i x = none ∨ loc i x = some q then
        K i x Φ else 0) Φ (Kop q i) := by
      intro q i
      fin_cases i
      · intro f
        have e : (fun x : Q => (if (some x : Option Q) = none ∨ some x = some q then KB x Φ else 0) f) =
            fun x => if x = q then KB q Φ f else 0 := funext fun x => by
          by_cases hx : x = q
          · subst hx; simp
          · rw [if_neg (by simp [hx]), if_neg hx]
            rfl
        show HasSum (fun x : Q => (if (some x : Option Q) = none ∨ some x = some q then KB x Φ else 0) f) _
        rw [e]
        exact hasSum_ite_eq q _
      · intro f
        show HasSum (fun x : IA => (if (none : Option Q) = none ∨ (none : Option Q) = some q then KA x Φ else 0) f) _
        simp only [true_or, if_true]
        exact hAx f
    have h := hE Φ Kop hΦ hK
    rw [show (∑ q, (chainComp 2 (fun _ => Fine → Mat) (restA (fun _ => restCLM S N) ((fun _ _ => none) q))
        (Kop q)).comp (KZ q Φ)) = ∑ q, (KB q Φ).comp (Aop.comp (KZ q Φ)) from
      Finset.sum_congr rfl fun q _ => by rw [chainComp_two_const]; rfl] at h
    exact h

end WalkFamilies
end CoreLean

end
