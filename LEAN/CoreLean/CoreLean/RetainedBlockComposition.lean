module

public import CoreLean.Composition
public import CoreLean.WalkXKernel
public import CoreLean.HolderNorm
public import CoreLean.SequenceIndex

@[expose] public section

/-! Composition of physical block bounds on a sequence of domains. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds Transports SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option quotPrecheck false in
local notation "K[" y "]" => S.L ^ S.toDomSeq.sc (y : Bp S).1
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "spacing[" y "]" => a0 S * aB S y
local notation "Rphys" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- The objects equipped with block norms in the manuscript. -/
inductive RetainedBlockKind
  | source (components : ℕ)
  | field (components : ℕ)
  | siteData
  | bondData

/-- Sources and fields are families of scalar forms on the fine torus. -/
def RetainedBlockObject (S : SeqDom) (N : ℕ) : RetainedBlockKind → Type
  | .source k | .field k => Fin k → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ
  | .siteData => Bp S → Matrix (Fin N) (Fin N) ℂ
  | .bondData => SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ

/-- The source, field, and data block norms, with physical spacings. -/
def retainedBlockNorm (U : Config N (SequenceAverages.N0 S)) (β : ℝ) :
    (kind : RetainedBlockKind) → RetainedBlockObject S N kind → Bp S → ℝ
  | .source _, f, y => sSup {t | ∃ x ∈ block[y], t = ‖fun i => f i x‖}
  | .field k, u, y =>
      let D (j : Fin k × Fin 4) := Dfw (a0 S : ℂ) U j.2 (u j.1)
      sSup {t | ∃ x ∈ block[y], t = (spacing[y])⁻¹ * ‖fun i => u i x‖ + ‖fun j => D j x‖} +
      sSup {t | ∃ j x x' γ, Blocks.dinf x y.1 < K[y] ∧ Blocks.dinf x' y.1 < K[y] ∧
        x ≠ x' ∧ IsShortest x x' γ ∧
        t = ((Blocks.d1 x x' : ℝ) / aB S y)^(-β) * ‖Ad (U.hol γ) (D j x') - D j x‖}
  | .siteData, f, y => ‖f y‖
  | .bondData, f, y => sSup {t | ∃ c : SequenceIndex.LBond S, c.1.2.1 = S.ef y.1 ∧ t = ‖f c‖}

/-- Agreement on the restriction of a source, field or data to a region. -/
def retainedBlockRestriction (X : Set (Tor (ellT S.L S.mT))) :
    (kind : RetainedBlockKind) → RetainedBlockObject S N kind → RetainedBlockObject S N kind → Prop
  | .source _, f, g | .field _, f, g => ∀ i, Set.EqOn (f i) (g i) (S.ef ⁻¹' X)
  | .siteData, f, g => Set.EqOn f g {y | S.ef y.1 ∈ X}
  | .bondData, f, g => Set.EqOn f g {c | c.1.2.1 ∈ X}

/-- The determining sites of a region of the torus. -/
def retainedCompositionBlocks (X : Set (Tor (ellT S.L S.mT))) : Finset (Bp S) := by
  classical
  exact Finset.univ.filter (fun y => S.ef y.1 ∈ X)

/-- A physical block bound in the specified region. -/
structure RetainedBlockBound (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    {kind kind' : RetainedBlockKind}
    (T : RetainedBlockObject S N kind → RetainedBlockObject S N kind')
    (X : Set (Tor (ellT S.L S.mT))) (b : ℝ) (p : ℤ) (δ : ℝ) : Prop where
  depends : ∀ f g, retainedBlockRestriction X kind f g → T f = T g
  estimate : BlockCalc.BB (fun y => spacing[y]) (dB S) T (retainedBlockNorm U β kind)
    (retainedBlockNorm U β kind') (retainedCompositionBlocks X) (retainedCompositionBlocks X) b p δ

/-- The weighted-distance setting for the actual determining blocks. -/
def retainedCompositionSetting (S : SeqDom) : Composition.Setting (Bp S) where
  j y := S.toDomSeq.sc y.1
  d := dB S
  d_nonneg := dB_nonneg S
  L := S.L
  one_le_L := by exact_mod_cast S.Lpos
  a₀ := a0 S
  a₀_pos := a0_pos S
  RM := (S.R * S.L ^ S.mM : ℕ)
  RM_pos := S.RMS_pos
  layer y y' := by
    have h := S.sc_sub_le_dF y.1 y'.1
    have hs : |(S.toDomSeq.sc y.1 : ℝ) - S.toDomSeq.sc y'.1| - 1 ≤
        dB S y y' / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
      sub_le_iff_le_add.mpr (h.trans_eq (add_comm _ _))
    simpa only [mul_comm] using (le_div_iff₀ S.RMS_pos).mp hs

def compositionInfDistance {P : Type} [DecidableEq P]
    (B : Composition.Setting P) (X : ℕ → Finset P) (n : ℕ) (y y' : P) : ENNReal :=
  ⨅ z : {z : ℕ → P // Composition.Admissible X z n},
    ENNReal.ofReal (Composition.chainLen B y y' z.1 n)

/-- The infimum of the lengths of chains through successive intersections.
A missing chain gives infinite distance. -/
def retainedCompositionDistance (X : ℕ → Set (Tor (ellT S.L S.mT))) (n : ℕ)
    (y y' : Bp S) : ENNReal :=
  compositionInfDistance (retainedCompositionSetting S)
    (fun m => retainedCompositionBlocks (X m)) n y y'

/-- Exponential decay for a chain distance, with value zero at infinity. -/
def retainedCompositionDecay (r : ℝ) (d : ENNReal) : ℝ :=
  if d = ⊤ then 0 else Real.exp (-(r * d.toReal))

/-- The partial products of the typed operators ordered from right to left. -/
def retainedBlockCompositionApply {n : ℕ} {kind : Fin (n + 2) → RetainedBlockKind}
    (T : ∀ i : Fin (n + 1),
      RetainedBlockObject S N (kind i.castSucc) → RetainedBlockObject S N (kind i.succ))
    (f : RetainedBlockObject S N (kind 0)) (i : Fin (n + 2)) : RetainedBlockObject S N (kind i) :=
  Fin.induction f (fun i z => T i z) i

/-- Composition of n + 1 physical block bounds with the exact decay
through the successive regions and the constant of the summation lemma. -/
def RetainedBlockCompositionTheorem (U : Config N (SequenceAverages.N0 S)) : Prop :=
  ∀ {α δ σ β : ℝ}, 0 < α → α < 1 → 0 < δ → 0 ≤ σ → 0 < β → β < 1 →
    S.toContSeq.r1 (α / 2) δ ≤ Rphys → 2 * σ * Real.log S.L ≤ α * δ * Rphys →
    ∀ (n : ℕ) (kind : Fin (n + 2) → RetainedBlockKind)
      (T : ∀ i : Fin (n + 1),
        RetainedBlockObject S N (kind i.castSucc) → RetainedBlockObject S N (kind i.succ))
      (X : ℕ → Set (Tor (ellT S.L S.mT))) (b : ℕ → ℝ) (p : ℕ → ℤ),
      (∀ i ≤ n, 0 ≤ b i) → (∀ i : Fin (n + 1), RetainedBlockBound U β (T i) (X i) (b i) (p i) δ) →
      (∀ m < n, |((∑ i ∈ Finset.range (m + 1), p i : ℤ) : ℝ)| ≤ σ) →
      ∀ (f : RetainedBlockObject S N (kind 0)) (y : Bp S), S.ef y.1 ∈ X n →
      let last := Fin.last (n + 1)
      let c₁ := S.toContSeq.c1 (α / 2) δ
      retainedBlockNorm U β (kind last) (retainedBlockCompositionApply T f last) y ≤
        (c₁ * (S.L : ℝ)^σ)^n * (∏ i ∈ Finset.range (n + 1), b i) *
        spacing[y]^(∑ i ∈ Finset.range (n + 1), p i) *
        ∑ y' ∈ retainedCompositionBlocks (X 0),
          retainedCompositionDecay ((1 - α) * δ) (retainedCompositionDistance X n y y') *
            retainedBlockNorm U β (kind 0) f y'

private theorem retainedBlockNorm_nonneg (U : Config N (SequenceAverages.N0 S)) (β : ℝ)
    (k : RetainedBlockKind) (f : RetainedBlockObject S N k) (y : Bp S) :
    0 ≤ retainedBlockNorm U β k f y := by
  cases k
  · apply Real.sSup_nonneg
    rintro _ ⟨_, _, rfl⟩
    exact norm_nonneg _
  · apply add_nonneg
    · apply Real.sSup_nonneg
      rintro _ ⟨_, _, rfl⟩
      have ha : 0 ≤ spacing[y] := mul_nonneg (a0_pos S).le (aB_pos S y).le
      positivity
    · apply Real.sSup_nonneg
      rintro _ ⟨_, _, _, _, _, _, _, _, rfl⟩
      exact mul_nonneg (Real.rpow_nonneg
        (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _) (norm_nonneg _)
  · exact norm_nonneg _
  · apply Real.sSup_nonneg
    rintro _ ⟨_, _, rfl⟩
    exact norm_nonneg _

private theorem retainedCompositionSummation {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ)
    (hRM : S.toContSeq.r1 (α / 2) δ ≤ Rphys) (y : Bp S) :
    ∑ y' : Bp S, Real.exp (-(α / 2 * δ) * dB S y y') ≤ S.toContSeq.c1 (α / 2) δ := by
  classical
  have h := S.summation_fine (half_pos hα) hδ hRM y.2
  rw [Finset.sum_subtype _ (fun _ => Iff.rfl)] at h
  simpa only [dB, neg_mul] using h

private theorem compositionWeight_le_decay {P : Type} [Fintype P] [DecidableEq P]
    (B : Composition.Setting P) {α δ : ℝ} (hα : α < 1) (hδ : 0 < δ)
    (X : ℕ → Finset P) (n : ℕ) (y y' : P) :
    Composition.W B α δ X n y y' ≤ retainedCompositionDecay ((1 - α) * δ)
      (compositionInfDistance B X n y y') := by
  let w := Composition.W B α δ X n y y'
  let d := compositionInfDistance B X n y y'
  let r := (1 - α) * δ
  have hr : 0 < r := mul_pos (sub_pos.mpr hα) hδ
  have hle (z : ℕ → P) (hz : Composition.Admissible X z n) :
      d ≤ ENNReal.ofReal (Composition.chainLen B y y' z n) :=
    iInf_le (fun z : {z : ℕ → P // Composition.Admissible X z n} =>
      ENNReal.ofReal (Composition.chainLen B y y' z.1 n)) ⟨z, hz⟩
  change w ≤ retainedCompositionDecay r d
  by_cases hd : d = ⊤
  · rw [retainedCompositionDecay, ite_eq_left hd]
    by_contra! hw
    let D := -Real.log w / r + 1
    have hNo (z : ℕ → P) (hz : Composition.Admissible X z n) :
        D ≤ Composition.chainLen B y y' z n := by
      have h := hle z hz
      rw [hd, top_le_iff] at h
      exact (ENNReal.ofReal_ne_top h).elim
    have hW : w ≤ Real.exp (-(r * D)) := by
      simpa only [w, r, neg_mul] using Composition.W_le_exp B hα hδ X n y y' D hNo
    have hlog : -(r * D) = Real.log w - r := by
      dsimp only [D]
      have hc : r * (-Real.log w / r) = -Real.log w := by field_simp
      rw [mul_add, hc, mul_one, neg_add, neg_neg, sub_eq_add_neg]
    rw [hlog] at hW
    have hlt : Real.exp (Real.log w - r) < w := by
      have h := Real.exp_lt_exp.mpr (sub_lt_self (Real.log w) hr)
      simpa only [Real.exp_log hw] using h
    exact (not_le_of_gt hlt) hW
  · rw [retainedCompositionDecay, ite_eq_right hd]
    have hFinite (z : ℕ → P) (hz : Composition.Admissible X z n) :
        d.toReal ≤ Composition.chainLen B y y' z n := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle z hz)
      have hn : 0 ≤ Composition.chainLen B y y' z n :=
        Finset.sum_nonneg fun _ _ => B.d_nonneg _ _
      simpa only [ENNReal.toReal_ofReal hn] using h
    simpa only [w, r, neg_mul] using Composition.W_le_exp B hα hδ X n y y' d.toReal hFinite

/-- The abstract chain weight is bounded by the exponential of the
physical chain infimum, including when the intersection chain is empty. -/
theorem retainedCompositionWeight_le_decay {α δ : ℝ} (hα : α < 1) (hδ : 0 < δ)
    (X : ℕ → Set (Tor (ellT S.L S.mT))) (n : ℕ) (y y' : Bp S) :
    Composition.W (retainedCompositionSetting S) α δ
      (fun m => retainedCompositionBlocks (X m)) n y y' ≤
      retainedCompositionDecay ((1 - α) * δ) (retainedCompositionDistance X n y y') :=
  compositionWeight_le_decay (retainedCompositionSetting S) hα hδ
    (fun m => retainedCompositionBlocks (X m)) n y y'
-- The intermediate object depends on the index of the partial product.
/-- The manuscript's composition estimate for the physical block norms. -/
theorem retained_block_composition (U : Config N (SequenceAverages.N0 S)) :
    RetainedBlockCompositionTheorem U := by
  classical
  intro α δ σ β hα hα₁ hδ hσ _ _ hRM hLog n kind T X b p hb hT hp f y _
  let B := retainedCompositionSetting S
  let Xb := fun m => retainedCompositionBlocks (X m)
  let b' (m : ℕ) := if m ≤ n then b m else 0
  let F (m : ℕ) (z : Bp S) :=
    if hm : m < n + 2 then
      retainedBlockNorm U β (kind ⟨m, hm⟩) (retainedBlockCompositionApply T f ⟨m, hm⟩) z
    else 0
  have hF (m : ℕ) (z : Bp S) : 0 ≤ F m z := by
    unfold F
    split
    · exact retainedBlockNorm_nonneg _ _ _ _ _
    · exact le_rfl
  have hStep (i : Fin (n + 1)) (z : Bp S) :
      F (i.val + 1) z = retainedBlockNorm U β (kind i.succ)
        (T i (retainedBlockCompositionApply T f i.castSucc)) z := by
    have hi : i.val + 1 < n + 2 := Nat.succ_lt_succ i.isLt
    simp only [F, dite_eq_left hi]
    change retainedBlockNorm U β (kind i.succ) (retainedBlockCompositionApply T f i.succ) z = _
    simp only [retainedBlockCompositionApply, Fin.induction_succ]
  have hZero (m : ℕ) (z : Bp S) (hz : z ∉ Xb m) : F (m + 1) z = 0 := by
    by_cases hm : m ≤ n
    · let i : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      have h := ((hT i).estimate (retainedBlockCompositionApply T f i.castSucc) z).1 hz
      exact (hStep i z).trans h
    · exact dite_eq_right (by omega)
  have hBound (m : ℕ) (z : Bp S) (hz : z ∈ Xb m) :
      F (m + 1) z ≤ b' m * B.a (B.j z)^p m *
        ∑ z' ∈ Xb m, Real.exp (-δ * B.d z z') * F m z' := by
    by_cases hm : m ≤ n
    · let i : Fin (n + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
      have h := ((hT i).estimate (retainedBlockCompositionApply T f i.castSucc) z).2 hz
      have hi : m < n + 2 := by omega
      have hiv : (i : ℕ) = m := rfl
      have hic : (⟨m, hi⟩ : Fin (n + 2)) = i.castSucc := Fin.ext rfl
      have hPrev (z' : Bp S) : F m z' =
          retainedBlockNorm U β (kind i.castSucc)
            (retainedBlockCompositionApply T f i.castSucc) z' := by
        simp only [F, dite_eq_left hi]
        exact congrArg (fun j : Fin (n + 2) =>
          retainedBlockNorm U β (kind j) (retainedBlockCompositionApply T f j) z') hic
      rw [show F (m + 1) z = _ from hStep i z]
      simpa only [Xb, B, b', ite_eq_left hm, Composition.Setting.a,
        retainedCompositionSetting, neg_mul, aB, hiv, hPrev] using h
    · simp [F, b', hm, show ¬m + 1 < n + 2 by omega]
  have hSum (z : Bp S) := retainedCompositionSummation hα hδ hRM z
  have hb' (m : ℕ) : 0 ≤ b' m := by
    unfold b'
    split
    · exact hb _ ‹m ≤ n›
    · exact le_rfl
  have hChain := Composition.chain_bound B hα hδ hσ hLog hSum Xb b' hb' p F hF hZero hBound n hp y
  have hProd : ∏ m ∈ Finset.range (n + 1), b' m = ∏ m ∈ Finset.range (n + 1), b m := by
    apply Finset.prod_congr rfl
    intro m hm
    exact ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hm))
  rw [hProd] at hChain
  have hStart (z : Bp S) : F 0 z = retainedBlockNorm U β (kind 0) f z := by
    have h0 : 0 < n + 2 := by omega
    simp only [F, dite_eq_left h0]
    change retainedBlockNorm U β (kind 0) (retainedBlockCompositionApply T f 0) z = _
    simp only [retainedBlockCompositionApply, Fin.induction_zero]
  have hLast : F (n + 1) y =
      retainedBlockNorm U β (kind (Fin.last (n + 1)))
        (retainedBlockCompositionApply T f (Fin.last (n + 1))) y :=
    dite_eq_left (Nat.lt_succ_self (n + 1))
  rw [hLast] at hChain
  simp only [hStart, B, Composition.Setting.a, retainedCompositionSetting] at hChain
  refine hChain.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ => ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (retainedCompositionWeight_le_decay hα₁ hδ X n y y')
      (retainedBlockNorm_nonneg U β (kind 0) f y')
  · have hc₁ : 0 ≤ S.toContSeq.c1 (α / 2) δ :=
      (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum y)
    have hB : 0 ≤ ∏ i ∈ Finset.range (n + 1), b i :=
      Finset.prod_nonneg fun i hi => hb i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    have hA : 0 < spacing[y] := mul_pos (a0_pos S) (aB_pos S y)
    change 0 ≤ (_ : ℝ) * _ * spacing[y]^(_ : ℤ)
    positivity

end

end CoreLean.WalkLocal
