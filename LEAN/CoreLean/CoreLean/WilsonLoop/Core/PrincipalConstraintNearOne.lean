module

public import CoreLean.RetainedUnitPairSum
public import CoreLean.WilsonLoop.Core.ComplexConstraintField
public import CoreLean.WilsonLoop.Core.MeanTransportNearOne

/-!
# The constraint field of data near `1` in the blocks

The constraint field of Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) `def:constraint-field`,
`𝖻(V, V₀)(c) = (i a_j)⁻¹ log(m_j(c₋)⁻¹ V(c) m_j(c₊) V₀(c)⁻¹)`, for complex data `V`, `V₀` with
values in `Gᶜ` which are within `δ` of `1` on the bonds which the factors `m_j` read, and with
`V(c)V₀(c)⁻¹` within `η` of `1`: it has values in `𝔤ᶜ` and `a_j‖𝖻(V, V₀)(c)‖ ≤ C(δ + η)` (Core, "The
constraint field" in the proofs of `lem:boundary-field-second` and `lem:boundary-field-third`, for
the bonds with ends in the boxes).

## Main statements

* `RetainedGauge.exists_principalConstraintFactor_near_one`: the factors `eq:block-mean-factor` are
  near `1`.
* `RetainedGauge.exists_principalConstraintField_near_one`: the constraint field is small.

## References

* Core `def:constraint-field`, `eq:block-mean-factor`, `lem:boundary-field-second`,
  `lem:moved-transports`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational MultiscaleAverages
  LatticePaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The transports in the block of an end of a bond read the data near `1`** (Core
`eq:block-mean-factor`), for data within `δ` of `1` on the bonds which the constraint field reads
there. -/
private theorem exists_trans_layerConfig_near_one (G : GaugeGroup N) [CompactSpace G.carrier]
    (L : ℕ) : ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (S : SeqDom), S.L = L →
      ∀ (V : LBond S → GLN) (c' : LBond S) {δ : ℝ}, 0 ≤ δ → δ ≤ c →
      (∀ b, criticalRegularConstraintUses S c' b → b ≠ c' →
        V b ∈ G.complexified ∧ ‖(V b : Mat) - 1‖ ≤ δ) →
      ∀ n, c'.scale = n + 1 → ∀ p : Tor (ellT S.L S.mT),
      (p = c'.val.2.1 ∨ p = S.bend c'.scale c'.val.2.1 c'.val.2.2) → p ∉ S.Ω (n + 1) →
      ∀ x, blockTransport .mean (layerConfig S V n) (up (hS S) S.mT S.k n (crd S (n + 1) p))
          (hS S) x ∈ G.complexified ∧
        ‖(blockTransport .mean (layerConfig S V n) (up (hS S) S.mT S.k n (crd S (n + 1) p))
          (hS S) x : Mat) - 1‖ ≤ C * δ := by
  obtain ⟨c, hc, H⟩ := RelativeAverage.exists_trans_near_one G
  refine ⟨c / (L + 1), by positivity, 2048 * (L + 1), by linarith [Nat.cast_nonneg (α := ℝ) L], ?_⟩
  intro S hL V c' δ hδ hδc hV n hn p hp hpΩ x
  have hnk : n < S.k := by
    have h : c'.scale ≤ S.k := c'.2.1
    omega
  have hh : (hS S : ℝ) ≤ L := by
    have := L_eq S
    exact_mod_cast (by omega : hS S ≤ L)
  have hSize := RetainedInteriorAveragesStep.level_size S hnk
  rw [le_div_iff₀' (by positivity)] at hδc
  have key := H (V := layerConfig S V n) (y := up (hS S) S.mT S.k n (crd S (n + 1) p)) (h := hS S)
    (δ := δ) (by omega) (le_trans (by gcongr) hδc) (fun μ z hz hz' ↦ ?_) hδ x
  · exact ⟨key.1, key.2.trans (by gcongr)⟩
  · unfold layerConfig
    dsimp only
    split
    · rename_i hRow
      refine hV _ (Or.inr ⟨n, hn, rfl, p, hp, hpΩ, ?_⟩) fun h ↦ ?_
      · change AxialReference.Bm _ (hS S) (crd S n (levelPoint S n z)) ∧
          AxialReference.Bm _ (hS S) (crd S n (levelPoint S n z) + unit _ μ)
        rw [RetainedInteriorStraddling.levelCoordinates S hnk.le]
        exact ⟨hz, hz'⟩
      · have : n = c'.scale := congrArg LBond.scale h
        omega
    · exact ⟨G.complexified.one_mem, by simpa using hδ⟩

/-- **The factors of the constraint field are near `1`** (Core `eq:block-mean-factor`; "the
logarithms are at most `CMς₃`, and so is their mean", the proof of `lem:boundary-field-second`): for
data `V`, `V₀` in `Gᶜ`, within `δ` of `1` on the bonds which the constraint field at `c'` reads in
the blocks of its ends, the factor at each of the ends is in `Gᶜ` and within `C δ` of `1`, with
numbers which depend on `G` and `L` only. -/
theorem exists_principalConstraintFactor_near_one [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (L : ℕ) : ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (S : SeqDom), S.L = L →
      ∀ (V V₀ : LBond S → GLN) (c' : LBond S) {δ : ℝ}, 0 ≤ δ → δ ≤ c →
      (∀ b, criticalRegularConstraintUses S c' b → b ≠ c' →
        V b ∈ G.complexified ∧ ‖(V b : Mat) - 1‖ ≤ δ) →
      (∀ b, criticalRegularConstraintUses S c' b → b ≠ c' →
        V₀ b ∈ G.complexified ∧ ‖(V₀ b : Mat) - 1‖ ≤ δ) →
      ∀ p : Tor (ellT S.L S.mT),
      (p = c'.val.2.1 ∨ p = S.bend c'.scale c'.val.2.1 c'.val.2.2) →
      principalConstraintFactor S V₀ V c'.scale p ∈ G.complexified ∧
        ‖(principalConstraintFactor S V₀ V c'.scale p : Mat) - 1‖ ≤ C * δ := by
  have hG := G.lieInput_of_compactSpace
  obtain ⟨c, hc, C, hC, H⟩ := exists_trans_layerConfig_near_one G L
  obtain ⟨r, hr, hlog⟩ := Metric.eventually_nhds_iff_ball.1
    (G.eventually_logM_mem_lieC_of_mem_complexified)
  refine ⟨min c (min (r / (16 * C)) (1 / (64 * C))), by positivity, 32 * C, by linarith, ?_⟩
  intro S hL V V₀ c' δ hδ hδc hV hV₀ p hp
  simp only [le_min_iff] at hδc
  obtain ⟨hδ₁, hδ₂, hδ₃⟩ := hδc
  rw [le_div_iff₀ (by positivity)] at hδ₂ hδ₃
  have hCδ : 0 ≤ C * δ := by positivity
  have h1 : (1 : GLN) ∈ G.complexified ∧ ‖((1 : GLN) : Mat) - 1‖ ≤ 32 * C * δ :=
    ⟨G.complexified.one_mem, by simpa using by positivity⟩
  obtain hs | ⟨n, hs⟩ : c'.scale = 0 ∨ ∃ n, c'.scale = n + 1 := by
    cases c'.scale <;> simp
  · rw [hs]
    exact h1
  rw [hs]
  by_cases hpΩ : p ∈ S.Ω (n + 1)
  · simpa only [principalConstraintFactor, ite_eq_left hpΩ] using h1
  simp only [principalConstraintFactor, ite_eq_right hpΩ]
  set z := up (hS S) S.mT S.k n (crd S (n + 1) p)
  -- the logarithms
  have hterm (x : BlockPaths.Pts (hS S)) :
      Logarithm.principalLog ((blockTransport .mean (layerConfig S V n) z (hS S) x *
        (blockTransport .mean (layerConfig S V₀ n) z (hS S) x)⁻¹ : GLN) : Mat) ∈ G.lieC ∧
      ‖Logarithm.principalLog ((blockTransport .mean (layerConfig S V n) z (hS S) x *
        (blockTransport .mean (layerConfig S V₀ n) z (hS S) x)⁻¹ : GLN) : Mat)‖ ≤ 16 * (C * δ) := by
    obtain ⟨h₁, h₂⟩ := H S hL V c' hδ hδ₁ hV n hs p hp hpΩ x
    obtain ⟨h₃, h₄⟩ := H S hL V₀ c' hδ hδ₁ hV₀ n hs p hp hpΩ x
    have h₅ := Units.norm_inv_sub_one_le_two_mul _ h₄ (by nlinarith)
    have hq : ‖((blockTransport .mean (layerConfig S V n) z (hS S) x *
        (blockTransport .mean (layerConfig S V₀ n) z (hS S) x)⁻¹ : GLN) : Mat) - 1‖ ≤
        8 * (C * δ) := by
      have h₆ := one_add_norm_mul_sub_one
        (blockTransport .mean (layerConfig S V n) z (hS S) x : Mat)
        ((blockTransport .mean (layerConfig S V₀ n) z (hS S) x)⁻¹ : GLN)
      rw [Units.val_mul]
      have h₇ := norm_nonneg ((blockTransport .mean (layerConfig S V n) z (hS S) x : Mat) - 1)
      have h₈ := norm_nonneg
        ((((blockTransport .mean (layerConfig S V₀ n) z (hS S) x)⁻¹ : GLN) : Mat) - 1)
      nlinarith
    rw [Logarithm.principalLog_eq_LogM (hq.trans_lt (by nlinarith))]
    refine ⟨hlog _ (mem_ball_iff_norm.2 (hq.trans_lt (by nlinarith))) _
      (G.complexified.mul_mem h₁ (G.complexified.inv_mem h₃)) rfl, ?_⟩
    exact (RegularAverages.norm_LogM_le (hq.trans (by nlinarith))).trans (by linarith)
  -- the mean of the logarithms
  set A : Mat := ((S.L : ℂ) ^ 4)⁻¹ • ∑ x, Logarithm.principalLog
    ((blockTransport .mean (layerConfig S V n) z (hS S) x *
      (blockTransport .mean (layerConfig S V₀ n) z (hS S) x)⁻¹ : GLN) : Mat)
  have hA : A ∈ G.lieC := (G.lieCSubmodule hG).smul_mem _
    ((G.lieCSubmodule hG).sum_mem fun x _ ↦ (hterm x).1)
  have hAn : ‖A‖ ≤ 16 * (C * δ) := by
    have hcard : (Fintype.card (BlockPaths.Pts (hS S)) : ℝ) = (S.L : ℝ) ^ 4 := by
      rw [L_eq S]
      exact RetainedUnit.card_pts _
    have hL₀ : (0 : ℝ) < (S.L : ℝ) ^ 4 := pow_pos (by exact_mod_cast S.Lpos) _
    rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hL₀]
    refine (norm_sum_le_of_le _ fun x _ ↦ (hterm x).2).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have e : A = Complex.I • (-Complex.I • A) := by
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  have hA' : ‖-Complex.I • A‖ ≤ 16 * (C * δ) := by
    rwa [norm_smul, norm_neg, Complex.norm_I, one_mul]
  rw [e]
  refine ⟨Subgroup.subset_closure ⟨_, (G.lieCSubmodule hG).smul_mem _ hA, rfl⟩, ?_⟩
  refine (norm_expU_I_smul_sub_one_le_two_mul (hA'.trans (by nlinarith))).trans ?_
  linarith

/-- **The constraint field of data near `1` in the blocks is small** (Core, "The constraint field"
in the proof of `lem:boundary-field-second`): there are numbers `c > 0` and `C ≥ 1`, depending on
`G`, `L` and `K` only, with the following property.  Let `V`, `V₀` be data in `Gᶜ`, within `δ ≤ c`
of `1` on the bonds which the constraint field at `c'` reads in the blocks of the ends of `c'`, let
`V(c')` and `V₀(c')` be in the group generated by `Gᶜ` and `G`, and let
`‖V(c')‖‖V(c')⁻¹‖ ≤ K` and `‖V(c')V₀(c')⁻¹ - 1‖ ≤ η ≤ c`.  Then `𝖻(V, V₀)(c')` lies in `𝔤ᶜ`, and
`a_j‖𝖻(V, V₀)(c')‖ ≤ C(δ + η)`. -/
theorem exists_principalConstraintField_near_one [NeZero N] (G : GaugeGroup N)
    [CompactSpace G.carrier] (L : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ c > (0 : ℝ), ∃ C ≥ (1 : ℝ), ∀ (S : SeqDom), S.L = L →
      ∀ (V V₀ : LBond S → GLN) (c' : LBond S) {δ η : ℝ}, 0 ≤ δ → δ ≤ c → η ≤ c →
      (∀ b, criticalRegularConstraintUses S c' b → b ≠ c' →
        V b ∈ G.complexified ∧ ‖(V b : Mat) - 1‖ ≤ δ) →
      (∀ b, criticalRegularConstraintUses S c' b → b ≠ c' →
        V₀ b ∈ G.complexified ∧ ‖(V₀ b : Mat) - 1‖ ≤ δ) →
      V c' ∈ G.complexified ⊔ G.carrier → V₀ c' ∈ G.complexified ⊔ G.carrier →
      ‖(V c' : Mat)‖ * ‖((V c')⁻¹ : GLN).val‖ ≤ K →
      ‖((V c' * (V₀ c')⁻¹ : GLN) : Mat) - 1‖ ≤ η →
      principalConstraintField S V V₀ c' ∈ G.lieC ∧
        c'.ac * ‖principalConstraintField S V V₀ c'‖ ≤ C * (δ + η) := by
  have hG := G.lieInput_of_compactSpace
  obtain ⟨c, hc, C, hC, H⟩ := exists_principalConstraintFactor_near_one G L
  obtain ⟨r, hr, hlog⟩ := Metric.eventually_nhds_iff_ball.1
    G.eventually_logM_mem_lieC_of_mem_sup
  have hKC : 1 ≤ K * C := one_le_mul_of_one_le_of_one_le hK hC
  refine ⟨min c (min (r / (32 * (K * C))) (1 / (64 * (K * C)))), by positivity, 16 * (K * C),
    by linarith, ?_⟩
  intro S hL V V₀ c' δ η hδ hδc hηc hV hV₀ hVc hV₀c hVK hη
  have hη₀ : 0 ≤ η := (norm_nonneg _).trans hη
  simp only [le_min_iff] at hδc hηc
  obtain ⟨hδ₁, hδ₂, hδ₃⟩ := hδc
  obtain ⟨-, hη₂, hη₃⟩ := hηc
  rw [le_div_iff₀ (by positivity)] at hδ₂ hδ₃ hη₂ hη₃
  obtain ⟨hm₁, hm₁'⟩ := H S hL V V₀ c' hδ hδ₁ hV hV₀ _ (Or.inl rfl)
  obtain ⟨hm₂, hm₂'⟩ := H S hL V V₀ c' hδ hδ₁ hV hV₀ _ (Or.inr rfl)
  set m₁ := principalConstraintFactor S V₀ V c'.scale c'.val.2.1
  set m₂ := principalConstraintFactor S V₀ V c'.scale (S.bend c'.scale c'.val.2.1 c'.val.2.2)
  have hCδ : 0 ≤ C * δ := by positivity
  have hKδ : 0 ≤ K * C * δ := by positivity
  have hKη : 0 ≤ K * C * η := by positivity
  have hle : C * δ ≤ K * C * δ := by nlinarith
  have hle' : η ≤ K * C * η := le_mul_of_one_le_left hη₀ hKC
  have hm₁'' := Units.norm_inv_sub_one_le_two_mul _ hm₁' (by nlinarith)
  have hm₂'' : ‖(((V c') * m₂ * (V c')⁻¹ : GLN) : Mat) - 1‖ ≤ K * C * δ := by
    have := Units.norm_conj_sub_one_le (V c') hVK hm₂'
    rw [Units.val_mul, Units.val_mul]
    exact this.trans_eq (mul_assoc _ _ _).symm
  have hquot : constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c' =
      m₁⁻¹ * (V c' * m₂ * (V c')⁻¹) * (V c' * (V₀ c')⁻¹) := by
    unfold constraintQuotientWithFactor
    group
    rfl
  have hq : ‖((constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c' : GLN) :
      Mat) - 1‖ ≤ 8 * (K * C) * (δ + η) := by
    rw [hquot, Units.val_mul, Units.val_mul]
    have h₁ := one_add_norm_mul_sub_one ((m₁⁻¹ : GLN) : Mat) ((V c' * m₂ * (V c')⁻¹ : GLN) : Mat)
    have h₂ := one_add_norm_mul_sub_one
      (((m₁⁻¹ : GLN) : Mat) * ((V c' * m₂ * (V c')⁻¹ : GLN) : Mat)) ((V c' * (V₀ c')⁻¹ : GLN) : Mat)
    have h₃ := norm_nonneg (((m₁⁻¹ : GLN) : Mat) - 1)
    have h₄ := norm_nonneg (((V c' * m₂ * (V c')⁻¹ : GLN) : Mat) - 1)
    have h₅ := norm_nonneg (((V c' * (V₀ c')⁻¹ : GLN) : Mat) - 1)
    have h₆ : ‖((m₁⁻¹ : GLN) : Mat) * ((V c' * m₂ * (V c')⁻¹ : GLN) : Mat) - 1‖ ≤
        4 * (K * C * δ) := by nlinarith
    have h₇ := norm_nonneg (((m₁⁻¹ : GLN) : Mat) * ((V c' * m₂ * (V c')⁻¹ : GLN) : Mat) - 1)
    nlinarith
  have hq₁ : 8 * (K * C) * (δ + η) ≤ 1 / 4 := by linarith
  have hmem : constraintQuotientWithFactor S (principalConstraintFactor S V₀) V V₀ c' ∈
      G.complexified ⊔ G.carrier := by
    rw [hquot]
    exact mul_mem (mul_mem (inv_mem (Subgroup.mem_sup_left hm₁))
      (mul_mem (mul_mem hVc (Subgroup.mem_sup_left hm₂)) (inv_mem hVc)))
      (mul_mem hVc (inv_mem hV₀c))
  have hac : 0 < c'.ac := c'.ac_pos
  unfold principalConstraintField
  simp only [Logarithm.principalLog_eq_LogM (hq.trans_lt (hq₁.trans_lt (by norm_num)))]
  refine ⟨(G.lieCSubmodule hG).smul_mem _ (hlog _ (mem_ball_iff_norm.2 (hq.trans_lt ?_)) _ hmem
    rfl), ?_⟩
  · linarith
  · rw [norm_smul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hac.le, mul_inv_cancel_left₀ hac.ne']
    exact (RegularAverages.norm_LogM_le (hq.trans (by linarith))).trans (by linarith)

end CoreLean.RetainedGauge
