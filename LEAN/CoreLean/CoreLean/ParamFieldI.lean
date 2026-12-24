module

public import CoreLean.ParamFieldH
public import CoreLean.KindsNorms
public import CoreLean.MW2e9
public import CoreLean.LocalUnitsIIIFamily
public import CoreLean.KindsWeightedT
public import CoreLean.WalkUnitsL2WDD

@[expose] public section

/-!
# `prop:parameter-field`(viii): a source supported on a set

An operator with a block bound `(b, 1, δ')` from sources to fields, applied to a source whose forms vanish outside a
set `S` of sites and whose block norms are at most `γ'a_{j(y')}^{-3}`, has at `y` the norm
`a_j²N_y ≤ b L³e^{2Lδ'}c₁(¼, δ')γ'e^{-δ'd(y,S)/2}` (`source_decay`): a point `y'` whose block norm of the source is not
zero has a site of `S` in its window, at the weighted distance at most `4L` (`dF_window_le`); the ratio of the
spacings is at most `Le^{λd}`, `λ = log L/(RM)` (`pow_sc_le_dF`), with `12λ ≤ δ'`; and `eq:summation` sums the rest
(the core, proof of `prop:parameter-field`(viii), "with the comparison of the spacings of Lemma `lem:distance`(ii)
and `eq:summation`").
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
/-- A site of the window of `y` is at the weighted distance at most `4L` from `y`. -/
lemma dF_window_le (hRM : (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (y : Bp S) {x : Fine}
    (hx : (Blocks.dinf y.1 x : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1) : S.dF y.1 x ≤ 4 * S.L := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h1 := S.dF_le_near (c := 1) (by simpa using hRM) y.1 x (by simpa using hx)
  have hd1 : (Blocks.d1 y.1 x : ℝ) ≤ 4 * Blocks.dinf y.1 x := by exact_mod_cast S.d1_le_four_dinf y.1 x
  set j := S.toDomSeq.sc y.1 with hj
  have hpow : (S.L : ℝ) ^ j ≤ S.L * (S.L : ℝ) ^ (j - 1) := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]
      simpa using hL1
    · rw [← pow_succ', Nat.sub_add_cancel hpos]
  have hp0 : 0 < (S.L : ℝ) ^ (j - 1) := by positivity
  refine h1.trans ?_
  rw [div_le_iff₀ hp0]
  nlinarith only [hd1, hx, hpow, hp0, hL1]

/-- **The block norm of a source vanishing on the window of `y` is zero.** -/
lemma divKind_blk_eq_zero (β : ℝ) (U : Config N (SequenceAverages.N0 S)) (s : Src) (y : Bp S)
    (h : ∀ x, (x ∈ blockTilde y ∨ x ∈ (blockOf y : Set Fine)) →
      (∀ i j, s.1 i j x = 0) ∧ s.2.1 x = 0 ∧ ∀ i, s.2.2 i x = 0) :
    (divKind (N := N) (S := S) β).blk U s y = 0 := by
  have hsup : ∀ {ι : Type} [Fintype ι] (F : ι → Fine → Mat) (X : Set Fine), (∀ x ∈ X, ∀ i, F i x = 0) →
      supSet F X = 0 := by
    intro ι _ F X hF
    refine le_antisymm (Real.sSup_le ?_ le_rfl) (Real.sSup_nonneg fun _ ⟨_, _, ht⟩ => ht ▸ norm_nonneg _)
    rintro _ ⟨x, hx, rfl⟩
    have : (fun i => F i x) = 0 := funext fun i => hF x hx i
    rw [this, norm_zero]
  have hhol : ∀ {ι : Type} (F : ι → Fine → Mat), (∀ x ∈ blockTilde y, ∀ i, F i x = 0) →
      localHolder U β F y = 0 := by
    intro ι F hF
    refine le_antisymm (Real.sSup_le ?_ le_rfl) (Real.sSup_nonneg ?_)
    · rintro _ ⟨j, x, x', γ, hx, hx', -, -, rfl⟩
      rw [hF x hx j, hF x' hx' j]
      simp [Ad]
    · rintro _ ⟨j, x, x', γ, -, -, -, -, rfl⟩
      exact mul_nonneg (Real.rpow_nonneg (div_nonneg (by positivity) (aB_pos S y).le) _) (norm_nonneg _)
  show supSet s.2.2 (blockOf y : Set Fine) + (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ *
      (supSet (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) (blockTilde y) +
        localHolder U β (fun i : Fin 4 × Fin 4 => s.1 i.1 i.2) y +
        supSet (fun _ : Unit => s.2.1) (blockTilde y) + localHolder U β (fun _ : Unit => s.2.1) y) = 0
  rw [hsup _ _ (fun x hx i => (h x (Or.inr hx)).2.2 i),
    hsup _ _ (fun x hx i => (h x (Or.inl hx)).1 i.1 i.2),
    hhol _ (fun x hx i => (h x (Or.inl hx)).1 i.1 i.2),
    hsup _ _ (fun x hx _ => (h x (Or.inl hx)).2.1),
    hhol _ (fun x hx _ => (h x (Or.inl hx)).2.1)]
  simp

/-- **The decay of an operator with a block bound on a source supported on a set** (`prop:parameter-field`(viii),
first bound). -/
theorem source_decay (β : ℝ) {U : Config N (SequenceAverages.N0 S)} {T : Src → Form1 N (SequenceAverages.N0 S)}
    {X : Set Fine} {b δ' : ℝ} (hT : HasBlockBound (divKind β) (fieldKind1 β) U T X b 1 δ') (hb : 0 ≤ b)
    (hδ' : 0 < δ') (hlog : 12 * Real.log S.L ≤ δ' * ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr : (S.toContSeq).r1 (1 / 4) δ' ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hRM : (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {s : Src} {Ss : Set Fine}
    (hS : ∀ x ∉ Ss, (∀ i j, s.1 i j x = 0) ∧ s.2.1 x = 0 ∧ ∀ i, s.2.2 i x = 0) {γ' : ℝ}
    (hγ : ∀ y', (SequenceAverages.a0 S * aB S y') ^ 3 * (divKind (N := N) (S := S) β).blk U s y' ≤ γ')
    (hγ0 : 0 ≤ γ') (y : Bp S) {d : ℝ} (hd : ∀ x ∈ Ss, d ≤ S.dF y.1 x) :
    (SequenceAverages.a0 S * aB S y) ^ 2 * (fieldKind1 (N := N) (S := S) β).blk U (T s) y ≤
      b * (S.L : ℝ) ^ 3 * Real.exp (2 * S.L * δ') * (S.toContSeq).c1 (1 / 4) δ' * γ' * Real.exp (-(δ' / 2 * d)) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith only [hL1]
  have ha0 := SequenceAverages.a0_pos S
  have hc1 := c1_nonnegS S (1 / 4) δ'
  have hRHS : 0 ≤ b * (S.L : ℝ) ^ 3 * Real.exp (2 * S.L * δ') * (S.toContSeq).c1 (1 / 4) δ' * γ' *
      Real.exp (-(δ' / 2 * d)) := by positivity
  have hay : 0 < SequenceAverages.a0 S * aB S y := mul_pos ha0 (aB_pos S y)
  by_cases hyX : y.1 ∈ X
  swap
  · rw [hT.2.1 s y hyX, mul_zero]; exact hRHS
  have hb1 := hT.2.2 s y hyX
  have hvbs : WalkLocal.vectorBlockSpacing S y.1 ^ (1 : ℤ) = SequenceAverages.a0 S * aB S y := by
    rw [zpow_one]; rfl
  rw [hvbs] at hb1
  -- the termwise bound
  set lam := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) with hlam
  have hRMpos : (0 : ℝ) < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := hL0.trans_le hRM
  have hlam3 : 3 * lam ≤ δ' / 4 := by
    rw [hlam, ← mul_div_assoc, div_le_iff₀ hRMpos]
    linarith only [hlog]
  have hlam0 : 0 ≤ lam := div_nonneg (Real.log_nonneg hL1) hRMpos.le
  have hterm : ∀ y' : Bp S, (SequenceAverages.a0 S * aB S y) ^ 3 *
      (Real.exp (-(δ' * S.dF y.1 y'.1)) * (divKind (N := N) (S := S) β).blk U s y') ≤
      (S.L : ℝ) ^ 3 * Real.exp (2 * S.L * δ') * γ' * Real.exp (-(δ' / 2 * d)) * Real.exp (-(δ' / 4 * dB S y y')) := by
    intro y'
    have hblk0 := divKind_blk_nonneg β U s y'
    by_cases hz : (divKind (N := N) (S := S) β).blk U s y' = 0
    · rw [hz, mul_zero, mul_zero]; positivity
    -- a site of the support in the window of `y'`
    obtain ⟨x, hxS, hxw⟩ : ∃ x ∈ Ss, x ∈ blockTilde y' ∨ x ∈ (blockOf y' : Set Fine) := by
      by_contra hno
      push Not at hno
      exact hz (divKind_blk_eq_zero β U s y' fun x hx => hS x fun hxS => by
        rcases hx with hx | hx
        · exact (hno x hxS).1 hx
        · exact (hno x hxS).2 hx)
    have hdx : S.dF y'.1 x ≤ 4 * S.L := by
      rcases hxw with hx | hx
      · refine dF_window_le hRM y' ?_
        have : Blocks.dinf x y'.1 < S.L ^ S.toDomSeq.sc y'.1 := hx
        rw [Blocks.dinf_comm] at this
        exact_mod_cast this
      · exact (dF_block_le y' hx).trans (by linarith only [hL1])
    have hD : d - 4 * S.L ≤ S.dF y.1 y'.1 := by
      have := S.dF_triangle y.1 y'.1 x
      linarith only [this, hdx, hd x hxS]
    -- the spacings
    have hsp := (WalkLocal.pow_sc_le_dF S y'.1 y.1).1
    rw [S.dF_comm y'.1 y.1, ← hlam] at hsp
    have hay' : 0 < SequenceAverages.a0 S * aB S y' := mul_pos ha0 (aB_pos S y')
    have hratio : SequenceAverages.a0 S * aB S y ≤ (SequenceAverages.a0 S * aB S y') *
        (S.L * Real.exp (lam * S.dF y.1 y'.1)) := by
      have e1 : aB S y = (S.L : ℝ) ^ S.toDomSeq.sc y.1 := rfl
      have e2 : aB S y' = (S.L : ℝ) ^ S.toDomSeq.sc y'.1 := rfl
      rw [e1, e2]
      calc SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1
          ≤ SequenceAverages.a0 S * (S.L * (S.L : ℝ) ^ S.toDomSeq.sc y'.1 * Real.exp (lam * S.dF y.1 y'.1)) :=
            mul_le_mul_of_nonneg_left hsp ha0.le
        _ = _ := by ring
    have hblk : (divKind (N := N) (S := S) β).blk U s y' ≤ γ' / (SequenceAverages.a0 S * aB S y') ^ 3 := by
      rw [le_div_iff₀ (by positivity), mul_comm]; exact hγ y'
    have hcube : (SequenceAverages.a0 S * aB S y) ^ 3 ≤ (SequenceAverages.a0 S * aB S y') ^ 3 *
        ((S.L : ℝ) ^ 3 * Real.exp (3 * lam * S.dF y.1 y'.1)) := by
      have h := pow_le_pow_left₀ hay.le hratio 3
      calc (SequenceAverages.a0 S * aB S y) ^ 3 ≤ ((SequenceAverages.a0 S * aB S y') *
            (S.L * Real.exp (lam * S.dF y.1 y'.1))) ^ 3 := h
        _ = _ := by
          rw [mul_pow (SequenceAverages.a0 S * aB S y') (S.L * Real.exp (lam * S.dF y.1 y'.1)),
            mul_pow (S.L : ℝ) (Real.exp (lam * S.dF y.1 y'.1)), ← Real.exp_nat_mul]
          push_cast; ring_nf
    have hD0 : 0 ≤ S.dF y.1 y'.1 := (S.toContSeq).dd_nonneg _ _
    -- the exponentials
    have hexp : Real.exp (3 * lam * S.dF y.1 y'.1) * Real.exp (-(δ' * S.dF y.1 y'.1)) ≤
        Real.exp (2 * S.L * δ') * Real.exp (-(δ' / 2 * d)) * Real.exp (-(δ' / 4 * dB S y y')) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have e : dB S y y' = S.dF y.1 y'.1 := rfl
      rw [e]
      nlinarith only [hlam3, hD, hD0, hδ']
    calc (SequenceAverages.a0 S * aB S y) ^ 3 *
          (Real.exp (-(δ' * S.dF y.1 y'.1)) * (divKind (N := N) (S := S) β).blk U s y')
        ≤ ((SequenceAverages.a0 S * aB S y') ^ 3 * ((S.L : ℝ) ^ 3 * Real.exp (3 * lam * S.dF y.1 y'.1))) *
          (Real.exp (-(δ' * S.dF y.1 y'.1)) * (γ' / (SequenceAverages.a0 S * aB S y') ^ 3)) :=
          mul_le_mul hcube (mul_le_mul_of_nonneg_left hblk (Real.exp_pos _).le)
            (mul_nonneg (Real.exp_pos _).le hblk0) (by positivity)
      _ = (S.L : ℝ) ^ 3 * γ' * (Real.exp (3 * lam * S.dF y.1 y'.1) * Real.exp (-(δ' * S.dF y.1 y'.1))) := by
          have hne : (SequenceAverages.a0 S * aB S y') ^ 3 ≠ 0 := pow_ne_zero _ hay'.ne'
          have hne' : aB S y' ≠ 0 := (aB_pos S y').ne'
          field_simp
      _ ≤ (S.L : ℝ) ^ 3 * γ' * (Real.exp (2 * S.L * δ') * Real.exp (-(δ' / 2 * d)) *
            Real.exp (-(δ' / 4 * dB S y y'))) := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  -- the sum
  have hsum : ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ X),
      (SequenceAverages.a0 S * aB S y) ^ 3 *
        (Real.exp (-(δ' * S.dF y.1 y'.1)) * (divKind (N := N) (S := S) β).blk U s y') ≤
      (S.L : ℝ) ^ 3 * Real.exp (2 * S.L * δ') * γ' * Real.exp (-(δ' / 2 * d)) * (S.toContSeq).c1 (1 / 4) δ' := by
    calc _ ≤ ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ X),
          (S.L : ℝ) ^ 3 * Real.exp (2 * S.L * δ') * γ' * Real.exp (-(δ' / 2 * d)) *
            Real.exp (-(δ' / 4 * dB S y y')) := Finset.sum_le_sum fun y' _ => hterm y'
      _ ≤ ∑ y' : Bp S, (S.L : ℝ) ^ 3 * Real.exp (2 * S.L * δ') * γ' * Real.exp (-(δ' / 2 * d)) *
            Real.exp (-(δ' / 4 * dB S y y')) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
      _ = (S.L : ℝ) ^ 3 * Real.exp (2 * S.L * δ') * γ' * Real.exp (-(δ' / 2 * d)) *
            ∑ y' : Bp S, Real.exp (-(δ' / 4 * dB S y y')) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (summation_quarter hδ' hr y) (by positivity)
  calc (SequenceAverages.a0 S * aB S y) ^ 2 * (fieldKind1 (N := N) (S := S) β).blk U (T s) y
      ≤ (SequenceAverages.a0 S * aB S y) ^ 2 * (b * (SequenceAverages.a0 S * aB S y) *
        ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ X),
          Real.exp (-(δ' * S.dF y.1 y'.1)) * (divKind (N := N) (S := S) β).blk U s y') :=
        mul_le_mul_of_nonneg_left hb1 (by positivity)
    _ = b * ∑ y' ∈ Finset.univ.filter (fun y' : WalkLocal.Bp S => y'.1 ∈ X),
          (SequenceAverages.a0 S * aB S y) ^ 3 *
            (Real.exp (-(δ' * S.dF y.1 y'.1)) * (divKind (N := N) (S := S) β).blk U s y') := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => ?_
        ring
    _ ≤ b * ((S.L : ℝ) ^ 3 * Real.exp (2 * S.L * δ') * γ' * Real.exp (-(δ' / 2 * d)) *
          (S.toContSeq).c1 (1 / 4) δ') := mul_le_mul_of_nonneg_left hsum hb
    _ = _ := by ring

end WalkFamilies
end CoreLean
