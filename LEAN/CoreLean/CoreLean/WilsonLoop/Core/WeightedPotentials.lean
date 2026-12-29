module

public import CoreLean.WilsonLoop.Core.PotentialData
public import CoreLean.WilsonLoop.Core.LayerPotentials
public import CoreLean.WilsonLoop.Core.LinearSizeCard
public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.Core.WeightedAction

/-!
# The potentials of the action with a weight

`prop:weighted-potentials` and `cor:weighted-potentials-pairs` (Core, `BALABAN_CORE.tex`) as one statement, at a quadruple
with any configuration `𝐔`; the background is the quadruple with `𝐔 = U_{n+1}`. The sites are sorted by the scale `i` of
their block in the old sequence and by the cube `Q` of `π_i` which contains them: `Q'` is the set of the sites of the scale
`i` in `Q`, so that the sets `Q'` partition the lattice.

* `rangedField_block`: the bound `eq:step-field-block` for the form `𝓗°(s)`.
* `weightSites`, `weightTerm`, `cubeTerms`, `weightedPot`: the sets `Q'`, the functions `Φ_τ`, the set `𝒯_w`, and the
  potential `𝐕_w(Y; q, A)`.
* `WeightSetting`, `WeightSetting.norm_constituent_le`, `WeightSetting.norm_weightedPot_le`,
  `WeightSetting.sum_weightedPot`, `weightedPot_congr_data`: the proposition.
-/

@[expose] public section

open scoped Classical Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A : Form1 N (nn (hS S) S.mT S.k n)} {Bb : ℝ}

/-- **The bound `eq:step-field-block` for the form `𝓗°(s)`**: in the block of the scale `j` of a site,
`a_j ‖𝓗°(s)‖ + a_j² ‖∇_𝐔 𝓗°(s)‖ ≤ (1/5) η₀ ω_M^{max{0, n-j-1}}`. -/
theorem rangedField_block {X₀ Z₀ : Finset (scaleGrid S n).Idx} (h : FieldData O U' v g A X₀ Z₀)
    (hnum : FieldNums O (Quad.move U' v) g A Bb) {p : (scaleGrid S n).Idx → ℂ} (hp : ∀ c, ‖p c‖ < Real.exp κp)
    (x : Site (SequenceAverages.N0 S)) :
    (∀ μ, vectorBlockSpacing (TT) x * ‖rangedField O (Quad.move U' v) g A X₀ Z₀ p μ x‖ ≤
      1 / 5 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb *
        layerOmega S F ^ (n - oldScale S n mw hmw' hC x - 1)) ∧
    ∀ μ ν, vectorBlockSpacing (TT) x ^ 2 *
        ‖Dfw (PairConcrete.aC (TT)) (Quad.move U' v).U μ (rangedField (S := S) O (Quad.move U' v) g A X₀ Z₀ p ν) x‖ ≤
      1 / 5 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb *
        layerOmega S F ^ (n - oldScale S n mw hmw' hC x - 1) := by
  have hadm := h.adm
  rw [← YSigma_gcells X₀ Z₀] at hadm
  have e : ((TT).toDomSeq).sc (blkPt (S := TT) x).1 = oldScale S n mw hmw' hC x := sc_bcB (S := TT) x
  have h1 : yNorm (S := TT) (Quad.move U' v).U F.β (rangedField (S := S) O (Quad.move U' v) g A X₀ Z₀ p) (blkPt x) ≤
      1 / 5 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb *
        layerOmega S F ^ (n - ((TT).toDomSeq).sc (blkPt (S := TT) x).1 - 1) :=
    layerOmega_eq_walkSeq S n mw hmw' hC F ▸
    yNorm_paramField_sub_le hG (O.pf _) hnum.C₁₉_nonneg (le_trans (by norm_num) hnum.L9)
      (div_pos hnum.δ_pos (by norm_num)) hnum.r1 (gT Z₀) h.gcells_subset U'
      (fun c => p (Function.invFun (gctr S n) c.1)) v h.lie h.skew hadm (fun c => hp _) _
      (fun c => rowsProj_mem hG _ _) (h.small Z₀ subset_rfl)
      (rowsQ_support S n mw hmw' hC hj hnum.RM hnum.RMT hG O.σ.cset O.σ.bset
        (fun c hc => (O.σ_c c).1 hc) (fun b hb => (O.σ_b b).1 hb) rM g _ A)
      hnum.Bb_nonneg (hnum.data X₀ Z₀ h.adm) (blkPt x)
  rw [e] at h1
  generalize 1 / 5 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb *
    layerOmega S F ^ (n - oldScale S n mw hmw' hC x - 1) = K at h1 ⊢
  generalize rangedField (S := S) O (Quad.move U' v) g A X₀ Z₀ p = H at h1 ⊢
  obtain ⟨h2, h3⟩ := site_le_yNorm (S := TT) (Quad.move U' v).U F.β H x
  have hv := (vectorBlockSpacing_pos (TT) x).le
  exact ⟨fun μ => ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => H i x) μ) hv).trans h2).trans h1,
    fun μ ν => ((mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i : Fin 4 × Fin 4 =>
      Dfw (PairConcrete.aC (TT)) (Quad.move U' v).U i.1 (H i.2) x) (μ, ν)) (pow_nonneg hv 2)).trans h3).trans h1⟩

/-! ### The terms -/

/-- The set `Q'` of the sites of the scale `i` in the cube `Q`. -/
def weightSites (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {hn : n ≤ S.k} (i : FinerIdx hn) : Finset (Site (SequenceAverages.N0 S)) :=
  univ.filter fun x => oldScale S n mw hmw' hC x = i.1 ∧ (FinerIdx.grid hn i.1).cubeOf x ∈ i.2

/-- The weight `w 1_{Q'}`. -/
def cutWeight (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {hn : n ≤ S.k} (w : Site (SequenceAverages.N0 S) → ℝ) (i : FinerIdx hn) (x : Site (SequenceAverages.N0 S)) : ℝ :=
  if x ∈ weightSites S n mw hmw' hC i then w x else 0

/-- **The function `Φ_τ(𝐇) = -A(w 1_{Q'}, e^{ia₀𝐇}𝐔)`.** -/
def weightTerm (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {hn : n ≤ S.k} (w : Site (SequenceAverages.N0 S) → ℝ) (W : Config N (SequenceAverages.N0 S)) (i : FinerIdx hn)
    (H : Form1 N (SequenceAverages.N0 S)) : ℂ :=
  -actionW (cutWeight S n mw hmw' hC w i) (expMul (((SequenceAverages.a0 S : ℝ)) : ℂ) H W)

/-- The pair `(i, {Q})`. -/
def cubeEmb (hn : n ≤ S.k) : (Σ a : Fin (n + 1), (FinerIdx.grid hn a).Idx) ↪ FinerIdx hn where
  toFun c := ⟨c.1, {c.2}⟩
  inj' := by
    rintro ⟨a, q⟩ ⟨a', q'⟩ h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    exact congrArg _ (Finset.singleton_injective (eq_of_heq h2))

/-- **The set `𝒯_w`** of the pairs of a scale `i ≤ n` and a cube of `π_i`. -/
def cubeTerms (hn : n ≤ S.k) : Finset (FinerIdx hn) := univ.map (cubeEmb hn)

theorem exists_of_mem_cubeTerms {hn : n ≤ S.k} {i : FinerIdx hn} (hi : i ∈ cubeTerms hn) : ∃ q, i.2 = {q} := by
  obtain ⟨c, -, rfl⟩ := Finset.mem_map.1 hi
  exact ⟨c.2, rfl⟩

theorem isConn_of_mem_cubeTerms {hn : n ≤ S.k} {i : FinerIdx hn} (hi : i ∈ cubeTerms hn) : Cubes.IsConn i.2 := by
  obtain ⟨q, hq⟩ := exists_of_mem_cubeTerms hi
  rw [hq]; exact Cubes.isConn_singleton q

/-- `d_i(Q) = 0`. -/
theorem size_of_mem_cubeTerms {hn : n ≤ S.k} {i : FinerIdx hn} (hi : i ∈ cubeTerms hn) : i.size = 0 := by
  obtain ⟨q, hq⟩ := exists_of_mem_cubeTerms hi
  refine le_antisymm ?_ i.size_nonneg
  refine (CubeGrid.linSize_le_card_sub_one (isConn_of_mem_cubeTerms hi)).trans_eq ?_
  rw [hq, Finset.card_singleton, Nat.cast_one, sub_self]

/-- The sites of `Q'` and their neighbours lie in `Q^{∼3}`. -/
theorem mem_dom_of_mem_weightSites {hn : n ≤ S.k} {i : FinerIdx hn} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ weightSites S n mw hmw' hC i) :
    x ∈ RetainedSmallField.fineSet S i.dom ∧ ∀ μ, x + unit _ μ ∈ RetainedSmallField.fineSet S i.dom := by
  have hq := (Finset.mem_filter.1 hx).2.2
  refine ⟨i.mem_dom_iff.2 (Cubes.mem_enlargeIter.2 ⟨_, hq, Cubes.near_refl _ _⟩), fun μ => i.mem_dom_iff.2 ?_⟩
  by_contra hne
  have h1 := CubeGrid.distGE_unionSites_enlargeIter (g := FinerIdx.grid hn i.1) i.2 0 3 x
    (CubeGrid.mem_unionSites.2 hq) (x + unit _ μ) (Finset.mem_compl.2 fun h => hne (by
      rw [zero_add] at h; exact CubeGrid.mem_unionSites.1 h))
  have h2 := dinf_add_unit x μ
  rw [Blocks.dinf_comm] at h2
  have h3 := (FinerIdx.grid hn i.1).side_pos
  omega

omit [NeZero N] in
theorem formReads_weightTerm {hn : n ≤ S.k} (w : Site (SequenceAverages.N0 S) → ℝ)
    (W : Config N (SequenceAverages.N0 S)) (i : FinerIdx hn) :
    FormReads i.dom (weightTerm S n mw hmw' hC w W i) := fun H H' h => by
  unfold weightTerm actionW
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_)
  by_cases hx : x ∈ weightSites S n mw hmw' hC i
  · obtain ⟨h1, h2⟩ := mem_dom_of_mem_weightSites hx
    have e : ∀ ρ, ∀ y ∈ RetainedSmallField.fineSet S i.dom, expMul (((SequenceAverages.a0 S : ℝ)) : ℂ) H W ρ y =
        expMul (((SequenceAverages.a0 S : ℝ)) : ℂ) H' W ρ y := fun ρ y hy => expMul_congr (h ρ y hy)
    unfold actionTerm
    rw [plaq_eq, plaq_eq, e μ x h1, e ν x h1, e ν _ (h2 μ), e μ _ (h2 ν)]
  · have h0 : cutWeight S n mw hmw' hC w i x = 0 := ite_eq_right hx
    rw [h0, Complex.ofReal_zero, zero_mul, zero_mul]

/-- **The potential `𝐕_w(Y; q, A)`.** -/
def weightedPot (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (q : Quad (TT) N) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (w : Site (SequenceAverages.N0 S) → ℝ) (Y : Finset (scaleGrid S n).Idx) : ℂ :=
  layerPot O q g A (cubeTerms hj.le) (weightTerm S n mw hmw' hC w q.U)
    (fun i hi => ⟨isConn_of_mem_cubeTerms hi, formReads_weightTerm w q.U i⟩) Y

/-- **`prop:weighted-potentials`(ii)**: the potential of `Y` is a function of `A` on the bonds in `Y`. -/
theorem weightedPot_congr_data {A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n)} {Y : Finset (scaleGrid S n).Idx}
    (h3L : 3 * S.L ≤ S.L ^ mw) (hR8 : 8 ≤ S.R) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (q : Quad (TT) N)
    (hA : ∀ μ z, levelPoint S n z ∈ gset S n Y → levelPoint S n (z + unit _ μ) ∈ gset S n Y → A₁ μ z = A₂ μ z)
    (w : Site (SequenceAverages.N0 S) → ℝ) : weightedPot O q g A₁ w Y = weightedPot O q g A₂ w Y :=
  constituentPot_congr_data h3L hR8 hlev q hA _ _

omit [NeZero N] in
/-- The sum of the functions `Φ_τ` is `-A(w, e^{ia₀𝐇}𝐔)`. -/
theorem sum_weightTerm (hn : n ≤ S.k) (w : Site (SequenceAverages.N0 S) → ℝ) (W : Config N (SequenceAverages.N0 S))
    (H : Form1 N (SequenceAverages.N0 S)) : ∑ i ∈ cubeTerms hn, weightTerm S n mw hmw' hC w W i H =
      -actionW w (expMul (((SequenceAverages.a0 S : ℝ)) : ℂ) H W) := by
  have h1 : ∀ x : Site (SequenceAverages.N0 S), ∑ i ∈ cubeTerms hn, (cutWeight S n mw hmw' hC w i x : ℂ) = w x := fun x => by
    have hx : oldScale S n mw hmw' hC x < n + 1 := Nat.lt_succ_iff.2 (GridMaps.walkSeq_sc_le S mw hmw' hC x)
    unfold cubeTerms
    rw [Finset.sum_map, Finset.sum_eq_single (⟨⟨_, hx⟩, (FinerIdx.grid hn ⟨_, hx⟩).cubeOf x⟩ :
      Σ a : Fin (n + 1), (FinerIdx.grid hn a).Idx)]
    · have h2 : x ∈ weightSites S n mw hmw' hC (cubeEmb hn ⟨⟨_, hx⟩, (FinerIdx.grid hn ⟨_, hx⟩).cubeOf x⟩) :=
        Finset.mem_filter.2 ⟨mem_univ _, rfl, Finset.mem_singleton_self _⟩
      exact congrArg _ (ite_eq_left h2)
    · rintro ⟨a, q⟩ - hne
      have h2 : x ∉ weightSites S n mw hmw' hC (cubeEmb hn ⟨a, q⟩) := fun h => hne (by
        obtain ⟨-, h3, h4⟩ := Finset.mem_filter.1 h
        have h5 : a = ⟨_, hx⟩ := Fin.ext h3.symm
        subst h5
        exact congrArg _ (Finset.mem_singleton.1 h4).symm)
      rw [show cutWeight S n mw hmw' hC w (cubeEmb hn ⟨a, q⟩) x = 0 from ite_eq_right h2, Complex.ofReal_zero]
    · exact fun h => absurd (mem_univ _) h
  unfold weightTerm
  rw [Finset.sum_neg_distrib]
  refine congrArg _ ?_
  unfold actionW
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · rw [← Finset.sum_mul, h1 x]
  · exact Finset.sum_const_zero

/-! ### The bound -/

/-- `Σ_{m ≤ n} L^{4m}(m+1)ω^{max{0, m-2}} ≤ 9L⁸` for `L⁴ω ≤ 1/2`. -/
theorem sum_weight_layers_le {L ω : ℝ} (hL3 : 3 ≤ L) (hω : 0 ≤ ω) (hLω : L ^ 4 * ω ≤ 1 / 2) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), L ^ (4 * m) * ((m + 1) * ω ^ (m - 2)) ≤ 9 * L ^ 8 := by
  have hL4 : (3 : ℝ) ^ 4 ≤ L ^ 4 := pow_le_pow_left₀ (by norm_num) hL3 4
  have hL0 : 0 ≤ L := by linarith only [hL3]
  have hL8 : 3 ^ 4 * L ^ 4 ≤ L ^ 8 := (mul_le_mul_of_nonneg_right hL4 (pow_nonneg hL0 4)).trans_eq (by ring)
  have h1 : ∀ K : ℕ, ∑ m ∈ Finset.range K, ((m : ℝ) + 3) * (1 / 2) ^ m = 8 - (K + 4) * (1 / 2) ^ K * 2 := fun K => by
    induction K with
    | zero => norm_num
    | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h2 : ∀ m : ℕ, L ^ (4 * (m + 2)) * (((m + 2 : ℕ) : ℝ) + 1) * ω ^ m ≤ L ^ 8 * (((m : ℝ) + 3) * (1 / 2) ^ m) := fun m => by
    have h3 := pow_le_pow_left₀ (by positivity) hLω m
    have h4 : L ^ (4 * (m + 2)) * (((m + 2 : ℕ) : ℝ) + 1) * ω ^ m = L ^ 8 * (((m : ℝ) + 3) * (L ^ 4 * ω) ^ m) := by
      push_cast; rw [mul_pow, ← pow_mul]; ring
    rw [h4]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) (by positivity)
  have hall : ∀ m : ℕ, 0 ≤ L ^ (4 * m) * (((m : ℝ) + 1) * ω ^ (m - 2)) := fun m => by positivity
  have h5 : ∑ m ∈ Finset.range (n + 1), L ^ (4 * m) * (((m : ℝ) + 1) * ω ^ (m - 2)) ≤
      ∑ m ∈ Finset.range (n + 2), L ^ (4 * m) * (((m : ℝ) + 1) * ω ^ (m - 2)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _)) fun m _ _ => hall m
  refine h5.trans ?_
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have h6 : ∑ m ∈ Finset.range n, L ^ (4 * (m + 1 + 1)) * ((((m + 1 + 1 : ℕ) : ℝ) + 1) * ω ^ (m + 1 + 1 - 2)) ≤ L ^ 8 * 8 := by
    refine (Finset.sum_le_sum fun m _ => (le_of_eq (by rw [mul_assoc]; rfl)).trans (h2 m)).trans ?_
    rw [← Finset.mul_sum, h1 n]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (0 : ℝ) ≤ (n + 4) * (1 / 2) ^ n * 2 := by positivity
    linarith only [this]
  have h7 : L ^ (4 * (0 + 1)) * ((((0 + 1 : ℕ) : ℝ) + 1) * ω ^ (0 + 1 - 2)) = 2 * L ^ 4 := by norm_num; ring
  have h8 : L ^ (4 * 0) * ((((0 : ℕ) : ℝ) + 1) * ω ^ (0 - 2)) = 1 := by norm_num
  rw [h7, h8]
  linarith only [h6, hL4, hL8]

/-- **The hypotheses of `prop:weighted-potentials` and `cor:weighted-potentials-pairs`** at a quadruple `q = Quad.move U' v`
with the configuration `𝐔`, for the domain `Y`: at the sites of the scale `i` in the cubes `Q` with `X̂_τ ⊂ Y` the adjoint
action of `𝐔` is bounded by `2`, `|𝐔(∂p) - 1| ≤ α (a₀/a_i)²` where `w ≠ 0`, and `|w| ≤ (n - i + 1) β̄`; and `L⁴ω_M ≤ 1/2`. -/
structure WeightSetting (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇)
    (U' : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))) (g : ℝ)
    (A : Form1 N (nn (hS S) S.mT S.k n)) (w : Site (SequenceAverages.N0 S) → ℝ) (α βw Bb cζ : ℝ)
    (Y : Finset (scaleGrid S n).Idx) : Prop where
  data : ∀ i ∈ cubeTerms hj.le, i.hat ⊆ Y → FieldData O U' v g A i.hat (Y \ i.hat)
  nums : FieldNums O (Quad.move U' v) g A Bb
  Lω : (S.L : ℝ) ^ 4 * layerOmega S F ≤ 1 / 2
  Ad_le : ∀ i ∈ cubeTerms hj.le, i.hat ⊆ Y → ∀ x ∈ weightSites S n mw hmw' hC i, w x ≠ 0 → ∀ μ, ∀ Z : Mat,
    ‖Ad ((Quad.move U' v).U μ x) Z‖ ≤ 2 * ‖Z‖
  plaq_le : ∀ i ∈ cubeTerms hj.le, i.hat ⊆ Y → ∀ x ∈ weightSites S n mw hmw' hC i, w x ≠ 0 → ∀ μ ν, μ ≠ ν →
    hs (((plaq (n := SequenceAverages.N0 S) (Quad.move U' v).U μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤
      α * (SequenceAverages.a0 S / sp S.L S.k i.1) ^ 2
  w_le : ∀ i ∈ cubeTerms hj.le, i.hat ⊆ Y → ∀ x ∈ weightSites S n mw hmw' hC i, |w x| ≤ ((n - i.1 : ℕ) + 1) * βw
  α_nonneg : 0 ≤ α
  α_le : Real.sqrt N * α ≤ 1 / 512
  βw_nonneg : 0 ≤ βw
  small : (2 + cζ) * (1 / 5 * (S.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb) ≤ 1 / 512
  cζ_nonneg : 0 ≤ cζ
  zeta : ∀ (k : Fin 4 → Fin (StepCubes.stepQ S n)) X, ZetaBounds S X n cζ (StepCubes.stepZeta S n k)

/-- The number `(2 + c_ζ) (1/5) L² η₀`. -/
def weightRho (S : SeqDom) (cζ η₀ : ℝ) : ℝ := (2 + cζ) * (1 / 5 * (S.L : ℝ) ^ 2 * η₀)

namespace WeightSetting

variable {w : Site (SequenceAverages.N0 S) → ℝ} {α βw cζ : ℝ} {Y : Finset (scaleGrid S n).Idx}
  (h : WeightSetting O U' v g A w α βw Bb cζ Y)
include h

theorem η₀_nonneg : 0 ≤ FieldNums.η₀ hmw' hC F κp C₁₉ Bb := by
  have h1 := h.nums.C₁₉_nonneg
  have h2 := h.nums.c1
  have h3 := h.nums.Bb_nonneg
  unfold FieldNums.η₀; positivity

theorem omega_mem : 0 ≤ layerOmega S F ∧ layerOmega S F ≤ 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 ?_)⟩
  have := h.nums.δ_pos
  positivity

/-- **The field on the bonds of the plaquettes of `Q'`** in the unit `a_i`, with the number
`h_i = (1/5) L² η₀ ω_M^{max{0, n-i-2}}`. -/
theorem field_le {i : FinerIdx hj.le} (hi : i ∈ cubeTerms hj.le) (hY : i.hat ⊆ Y) {p : (scaleGrid S n).Idx → ℂ}
    (hp : ∀ Δ, ‖p Δ‖ < Real.exp κp) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ weightSites S n mw hmw' hC i) :
    (∀ μ, sp S.L S.k i.1 * ‖rangedField O (Quad.move U' v) g A i.hat (Y \ i.hat) p μ x‖ ≤
      1 / 5 * (S.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb * layerOmega S F ^ (n - i.1 - 2)) ∧
    (∀ μ ν, sp S.L S.k i.1 * ‖rangedField O (Quad.move U' v) g A i.hat (Y \ i.hat) p ν (x + unit _ μ)‖ ≤
      1 / 5 * (S.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb * layerOmega S F ^ (n - i.1 - 2)) ∧
    ∀ μ ν, sp S.L S.k i.1 ^ 2 * ‖Dfw (PairConcrete.aC (TT)) (Quad.move U' v).U μ
        (rangedField (S := S) O (Quad.move U' v) g A i.hat (Y \ i.hat) p ν) x‖ ≤
      1 / 5 * (S.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb *
        layerOmega S F ^ (n - i.1 - 2) := by
  obtain ⟨hω0, hω1⟩ := h.omega_mem
  have hη := h.η₀_nonneg
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith only [hL1]
  have hb := fun y => rangedField_block (h.data i hi hY) h.nums hp y
  have hscx : oldScale S n mw hmw' hC x = i.1 := (Finset.mem_filter.1 hx).2.1
  have hvb : ∀ y : Site (SequenceAverages.N0 S), vectorBlockSpacing (TT) y = sp S.L S.k (oldScale S n mw hmw' hC y) :=
    fun y => vectorBlockSpacing_eq_sp (TT) y
  -- the comparison of the units
  have key : ∀ (y : Site (SequenceAverages.N0 S)) (z : Mat), (i.1 : ℕ) ≤ oldScale S n mw hmw' hC y + 1 →
      oldScale S n mw hmw' hC y ≤ i.1 + 1 → vectorBlockSpacing (TT) y * ‖z‖ ≤
        1 / 5 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb *
          layerOmega S F ^ (n - oldScale S n mw hmw' hC y - 1) →
      sp S.L S.k i.1 * ‖z‖ ≤
        1 / 5 * (S.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb *
          layerOmega S F ^ (n - i.1 - 2) := by
    intro y z h1 h2 h3
    rw [hvb y] at h3
    have hsp := Lattices.sp_pos (k := S.k) S.Lpos (oldScale S n mw hmw' hC y)
    have h4 : sp S.L S.k i.1 ≤ (S.L : ℝ) ^ 2 * sp S.L S.k (oldScale S n mw hmw' hC y) := by
      have h5 : (S.L : ℝ) ^ (i.1 : ℕ) ≤ (S.L : ℝ) ^ (2 + oldScale S n mw hmw' hC y) := pow_le_pow_right₀ hL1 (by omega)
      have h6 := mul_le_mul_of_nonneg_right h5 (Lattices.eta_pos (k := S.k) S.Lpos).le
      refine h6.trans_eq ?_
      unfold sp; rw [pow_add]; ring
    have h7 := pow_le_pow_of_le_one hω0 hω1 (show n - (i.1 : ℕ) - 2 ≤ n - oldScale S n mw hmw' hC y - 1 by omega)
    calc sp S.L S.k i.1 * ‖z‖ ≤ (S.L : ℝ) ^ 2 * sp S.L S.k (oldScale S n mw hmw' hC y) * ‖z‖ :=
          mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
      _ = (S.L : ℝ) ^ 2 * (sp S.L S.k (oldScale S n mw hmw' hC y) * ‖z‖) := mul_assoc _ _ _
      _ ≤ (S.L : ℝ) ^ 2 * (1 / 5 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb *
          layerOmega S F ^ (n - (i.1 : ℕ) - 2)) :=
          mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h7 (by positivity))) (by positivity)
      _ = _ := by ring
  have hω2 : layerOmega S F ^ (n - (i.1 : ℕ) - 1) ≤ layerOmega S F ^ (n - (i.1 : ℕ) - 2) :=
    pow_le_pow_of_le_one hω0 hω1 (by omega)
  refine ⟨fun μ => key x _ (by omega) (by omega) ((hb x).1 μ), fun μ ν => ?_, fun μ ν => ?_⟩
  · have hRM : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM := h.nums.RMT
    have hd : ∀ y : Site (SequenceAverages.N0 S), 1 ≤ (TT).L ^ ((TT).toDomSeq).sc y := fun y => Nat.one_le_pow _ _ S.Lpos
    have hd1 := dinf_add_unit x μ
    have h1 : oldScale S n mw hmw' hC x ≤ oldScale S n mw hmw' hC (x + unit _ μ) + 1 :=
      ((TT).toDomSeq).sc_le_succ_of_dinf_le_pow (L_le_toDomSeq_RM hRM) (hd1.trans (hd x))
    have h2 : oldScale S n mw hmw' hC (x + unit _ μ) ≤ oldScale S n mw hmw' hC x + 1 :=
      ((TT).toDomSeq).sc_le_succ_of_dinf_le_pow (L_le_toDomSeq_RM hRM)
        ((Blocks.dinf_comm _ _).trans_le (hd1.trans (hd _)))
    exact key _ _ (by omega) (by omega) ((hb _).1 ν)
  · have h1 := (hb x).2 μ ν
    rw [hvb x, hscx] at h1
    refine h1.trans ?_
    have h2 : 1 / 5 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ 1 / 5 * (S.L : ℝ) ^ 2 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hL1)) hη
    exact mul_le_mul h2 hω2 (pow_nonneg hω0 _) (by positivity)

/-- **The bound `K_i` of a constituent.** -/
theorem norm_constituent_le {i : FinerIdx hj.le} (hi : i ∈ cubeTerms hj.le) (hY : i.hat ⊆ Y)
    {p : (scaleGrid S n).Idx → ℂ} (hp : ∀ Δ, ‖p Δ‖ < Real.exp κp) (k : Fin 4 → Fin (StepCubes.stepQ S n)) :
    ‖cauchyConstituent (weightTerm S n mw hmw' hC w (Quad.move U' v).U i) (StepCubes.stepZeta S n k)
        (rangedField O (Quad.move U' v) g A i.hat (Y \ i.hat) p)‖ ≤
      180 * ((S.L : ℝ) ^ S.mM) ^ 4 * βw * weightRho S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb) *
        (Real.sqrt N * α + 10 * weightRho S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb)) *
          (((n - i.1 : ℕ) + 1) * layerOmega S F ^ (n - i.1 - 2)) := by
  obtain ⟨hω0, hω1⟩ := h.omega_mem
  have hη := h.η₀_nonneg
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith only [hL1]
  have hc := h.cζ_nonneg
  have hβw := h.βw_nonneg
  have hα := h.α_nonneg
  set H := rangedField O (Quad.move U' v) g A i.hat (Y \ i.hat) p with hH
  set ε := layerOmega S F ^ (n - (i.1 : ℕ) - 2) with hε
  have hε0 : 0 ≤ ε := pow_nonneg hω0 _
  have hε1 : ε ≤ 1 := pow_le_one₀ hω0 hω1
  set η₀ := FieldNums.η₀ hmw' hC F κp C₁₉ Bb with hη₀
  set ρ := weightRho S cζ η₀ with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ, weightRho]; positivity
  have hρe : (2 + cζ) * (1 / 5 * (S.L : ℝ) ^ 2 * η₀ * ε) = ρ * ε := by rw [hρ, weightRho]; ring
  have ha0 := SequenceAverages.a0_pos S
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos i.1
  have hratio : SequenceAverages.a0 S / sp S.L S.k i.1 = ((S.L : ℝ) ^ (i.1 : ℕ))⁻¹ := by
    have e : sp S.L S.k i.1 = (S.L : ℝ) ^ (i.1 : ℕ) * SequenceAverages.a0 S := rfl
    rw [e, div_mul_cancel_right₀ ha0.ne']
  have haa : SequenceAverages.a0 S ≤ sp S.L S.k i.1 := by
    have h1 : SequenceAverages.a0 S / sp S.L S.k i.1 ≤ 1 := by rw [hratio]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
    exact (div_le_one hsp).1 h1
  have hD : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖deriv (fun τ : ℂ => weightTerm S n mw hmw' hC w (Quad.move U' v).U i
      (scaleForm (fun x => (t : ℂ) + τ * StepCubes.stepZeta S n k x) H)) 0‖ ≤
      180 * #(weightSites S n mw hmw' hC i) * (SequenceAverages.a0 S / sp S.L S.k i.1) ^ 4 * (((n - i.1 : ℕ) + 1) * βw) *
        (ρ * ε) * (Real.sqrt N * α + 10 * (ρ * ε)) := fun t ht => by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht1 : ‖((t : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2
    have hsub : #((weightSites S n mw hmw' hC i).filter fun x => w x ≠ 0) ≤ #(weightSites S n mw hmw' hC i) := Finset.card_filter_le _ _
    have hb := weighted_action_bound (n := SequenceAverages.N0 S) (NeZero.one_le) ((weightSites S n mw hmw' hC i).filter fun x => w x ≠ 0)
      (w := cutWeight S n mw hmw' hC w i) (w₀ := ((n - i.1 : ℕ) + 1) * βw) (by positivity)
      (fun x hx => by
        have e : cutWeight S n mw hmw' hC w i x = w x := ite_eq_left (Finset.mem_filter.1 hx).1
        rw [e]; exact h.w_le i hi hY x (Finset.mem_filter.1 hx).1) (fun x hx => ite_eq_right_iff.2 fun h1 =>
          by_contra fun h2 => hx (Finset.mem_filter.2 ⟨h1, h2⟩)) (Quad.move U' v).U H (StepCubes.stepZeta S n k)
      (h := 1 / 5 * (S.L : ℝ) ^ 2 * η₀ * ε) (c := cζ) ha0 haa (by positivity) hc hα h.α_le
      (by rw [hρe]; exact (mul_le_of_le_one_right hρ0 hε1).trans h.small) (fun x hx => h.Ad_le i hi hY x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2)
      (fun x hx => h.plaq_le i hi hY x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2)
      (fun x hx μ => (h.field_le hi hY hp (Finset.mem_filter.1 hx).1).1 μ)
      (fun x hx μ ν _ => (h.field_le hi hY hp (Finset.mem_filter.1 hx).1).2.1 μ ν)
      (fun x hx μ ν _ => (h.field_le hi hY hp (Finset.mem_filter.1 hx).1).2.2 μ ν)
      (fun x => ⟨StepCubes.stepZeta_nonneg S n k x, StepCubes.stepZeta_le_one S n k x⟩)
      (fun x _ μ => by
        have hu : ∀ y, y ∈ RetainedSmallField.fineSet S (Set.univ : Set (Tor (ellT S.L S.mT))) := fun y => Set.mem_univ _
        refine ((h.zeta k Set.univ).lip x (hu x) (x + unit _ μ) (hu _)).trans ?_
        rw [mul_div_assoc, hratio]
        refine mul_le_mul_of_nonneg_left ?_ hc
        have h1 : (Blocks.d1 x (x + unit _ μ) : ℝ) ≤ 1 := by exact_mod_cast d1_add_unit_le x μ
        rw [div_eq_mul_inv]
        refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
        rw [one_mul]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hL1 (Nat.lt_succ_iff.1 i.1.2))) ht1
    rw [hρe] at hb
    have e : deriv (fun τ : ℂ => weightTerm S n mw hmw' hC w (Quad.move U' v).U i
        (scaleForm (fun x => (t : ℂ) + τ * StepCubes.stepZeta S n k x) H)) 0 =
        -DirectAction.Da (SequenceAverages.a0 S) (cutWeight S n mw hmw' hC w i) (Quad.move U' v).U H
          (StepCubes.stepZeta S n k) t := deriv.fun_neg
    rw [e, norm_neg]
    refine hb.trans ?_
    gcongr
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hD
  rw [sub_zero, abs_one, mul_one] at h1
  refine h1.trans ?_
  have hcard : (#(weightSites S n mw hmw' hC i) : ℝ) * (SequenceAverages.a0 S / sp S.L S.k i.1) ^ 4 ≤
      ((S.L : ℝ) ^ S.mM) ^ 4 := by
    obtain ⟨q, hq⟩ := exists_of_mem_cubeTerms hi
    have h2 : weightSites S n mw hmw' hC i ⊆ (FinerIdx.grid hj.le i.1).sites q := fun x hx => by
      have h3 := (Finset.mem_filter.1 hx).2.2
      rw [hq, Finset.mem_singleton] at h3
      exact CubeGrid.mem_sites.2 h3
    have h4 : (#(weightSites S n mw hmw' hC i) : ℝ) ≤ ((S.L : ℝ) ^ (S.mM + i.1)) ^ 4 := by
      have h5 := (Finset.card_le_card h2).trans_eq (CubeGrid.card_sites q)
      exact_mod_cast h5
    rw [hratio, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← mul_pow, ← pow_add]
    exact h4
  have hs : Real.sqrt N * α + 10 * (ρ * ε) ≤ Real.sqrt N * α + 10 * ρ := by
    linarith only [mul_le_of_le_one_right hρ0 hε1]
  have hNα : 0 ≤ Real.sqrt N * α := mul_nonneg (Real.sqrt_nonneg _) hα
  have hm : (0 : ℝ) ≤ ((n - i.1 : ℕ) : ℝ) + 1 := by positivity
  calc _ = 180 * ((#(weightSites S n mw hmw' hC i) : ℝ) * (SequenceAverages.a0 S / sp S.L S.k i.1) ^ 4) *
        (((n - i.1 : ℕ) + 1) * βw) * (ρ * ε) * (Real.sqrt N * α + 10 * (ρ * ε)) := by ring
    _ ≤ 180 * ((S.L : ℝ) ^ S.mM) ^ 4 * (((n - i.1 : ℕ) + 1) * βw) * (ρ * ε) * (Real.sqrt N * α + 10 * ρ) := by
        gcongr
    _ = _ := by ring

/-- **`prop:weighted-potentials`(iii)**, the bound `eq:weighted-potentials`. -/
theorem norm_weightedPot_le (hY : Cubes.IsConn Y) {κ' : ℝ} (hκ' : 0 ≤ κ') (hκκ : 13 * (18 * κ' + 1) ≤ κp - 1) :
    ‖weightedPot O (Quad.move U' v) g A w Y‖ ≤
      2 ^ 50 * PolymerGrid.D7 * ((S.L : ℝ) ^ S.mM) ^ 4 * (S.L : ℝ) ^ 8 * βw *
        weightRho S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb) *
          (Real.sqrt N * α + 10 * weightRho S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb)) *
            Real.exp (-((κ' - 1) * linearSize S n (gset S n Y))) := by
  obtain ⟨hω0, hω1⟩ := h.omega_mem
  have hη := h.η₀_nonneg
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hL0 : (0 : ℝ) < S.L := by linarith only [hL3]
  have hc := h.cζ_nonneg
  have hβw := h.βw_nonneg
  have hNα : 0 ≤ Real.sqrt N * α := mul_nonneg (Real.sqrt_nonneg _) h.α_nonneg
  set ρ := weightRho S cζ (FieldNums.η₀ hmw' hC F κp C₁₉ Bb) with hρ
  have hρ0 : 0 ≤ ρ := by rw [hρ, weightRho]; positivity
  set c₀ := 180 * ((S.L : ℝ) ^ S.mM) ^ 4 * βw * ρ * (Real.sqrt N * α + 10 * ρ) with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set f : ℕ → ℝ := fun m => ((m : ℝ) + 1) * layerOmega S F ^ (m - 2) with hf
  have hf0 : ∀ m, 0 ≤ f m := fun m => mul_nonneg (by positivity) (pow_nonneg hω0 _)
  set Bd : FinerIdx hj.le → ℝ := fun i => c₀ * f (n - i.1) with hBd
  have hBd0 : ∀ i, 0 ≤ Bd i := fun i => mul_nonneg hc₀0 (hf0 _)
  have hT := fun i (hi : i ∈ cubeTerms hj.le) =>
    (⟨isConn_of_mem_cubeTerms hi, formReads_weightTerm w (Quad.move U' v).U i⟩ :
      Cubes.IsConn i.2 ∧ FormReads i.dom (weightTerm S n mw hmw' hC w (Quad.move U' v).U i))
  have h1 := norm_cauchyPot_le (O := O) (g := g) (A := A) (T := (cubeTerms hj.le).attach) (hS₀ := mem_stepSupp hj.le)
    (τ := fun i => layerCauchyTerm i.1 (hT i.1 i.2).1 (weightTerm S n mw hmw' hC w (Quad.move U' v).U i.1) (hT i.1 i.2).2)
    hY (U₁ := U') (v₁ := v) (fun i _ hX => h.data i.1 i.2 hX)
    (fun i _ _ p _ t _ => (analyticAt_actionW_expMul _ _ _ _).neg) (Bd := fun i => Bd i.1)
    (fun i _ => hBd0 i.1) (fun i _ hX k _ p hp => h.norm_constituent_le i.2 hX hp k) hκ' hκκ
  refine h1.trans ?_
  have h2 := sum_finer_le (T := cubeTerms hj.le) (fun i hi => isConn_of_mem_cubeTerms hi) hY hκ' le_rfl (cG := 2 ^ 29)
    (by norm_num) hc₀0 zero_le_one (ϱ := fun j => (S.L : ℝ) ^ (4 * (n - (j : ℕ))) * f (n - j))
    (fun j => mul_nonneg (by positivity) (hf0 _)) (m := fun i => (#(stepActive S n i.natural) : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (fun i hi => i.card_active_le (isConn_of_mem_cubeTerms hi)) (Bd := Bd)
    (fun i hi _ => by
      refine mul_le_mul_of_nonneg_left (le_of_eq ?_) hc₀0
      rw [size_of_mem_cubeTerms hi, mul_zero, neg_zero, Real.exp_zero, add_zero, one_pow, mul_one, mul_one, one_div,
        mul_comm 4, pow_mul, mul_right_comm, mul_inv_cancel₀ (by positivity), one_mul])
  have h3 : ∑ j ∈ (cubeTerms hj.le).image Sigma.fst, (S.L : ℝ) ^ (4 * (n - (j : ℕ))) * f (n - j) ≤ 9 * (S.L : ℝ) ^ 8 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ =>
      mul_nonneg (by positivity) (hf0 _)).trans ?_
    rw [Fin.sum_univ_eq_sum_range (fun j => (S.L : ℝ) ^ (4 * (n - j)) * f (n - j)) (n + 1)]
    have h4 := Finset.sum_range_reflect (fun m => (S.L : ℝ) ^ (4 * m) * f m) (n + 1)
    rw [Nat.add_sub_cancel] at h4
    rw [h4]
    exact sum_weight_layers_le hL3 hω0 h.Lω n
  have hD7 : (0 : ℝ) < PolymerGrid.D7 := PolymerGrid.D7_pos
  refine le_trans (le_of_eq ?_) (h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le))
  · congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_attach (cubeTerms hj.le) fun i => if i.hat ⊆ Y then (#(stepActive S n i.natural) : ℝ) * Bd i *
      Real.exp (κ' * linearSize S n (gset S n i.hat)) else 0
  · refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans ?_
    have h5 : 0 ≤ PolymerGrid.D7 * ((S.L : ℝ) ^ S.mM) ^ 4 * (S.L : ℝ) ^ 8 * βw * ρ * (Real.sqrt N * α + 10 * ρ) := by
      positivity
    calc _ = 2 ^ 38 * 9 * 180 * (PolymerGrid.D7 * ((S.L : ℝ) ^ S.mM) ^ 4 * (S.L : ℝ) ^ 8 * βw * ρ *
          (Real.sqrt N * α + 10 * ρ)) := by rw [hc₀]; ring
      _ ≤ 2 ^ 50 * (PolymerGrid.D7 * ((S.L : ℝ) ^ S.mM) ^ 4 * (S.L : ℝ) ^ 8 * βw * ρ *
          (Real.sqrt N * α + 10 * ρ)) := mul_le_mul_of_nonneg_right (by norm_num) h5
      _ = _ := by ring

end WeightSetting

/-- **`prop:weighted-potentials`(i)**: if the forms at the parameters one are one form `𝓗` and `U_n` is the transform of
`e^{ia₀𝓗}𝐔`, the sum of the potentials is `-A(w, U_n) + A(w, 𝐔)`. -/
theorem WeightSetting.sum_weightedPot {w : Site (SequenceAverages.N0 S) → ℝ} {α βw cζ : ℝ}
    (h : WeightSetting O U' v g A w α βw Bb cζ univ) (hκ : 1 ≤ κp) {ℋ : Form1 N (SequenceAverages.N0 S)}
    (hone : ∀ i ∈ cubeTerms hj.le, rangedField O (Quad.move U' v) g A i.hat (univ \ i.hat) (fun _ => 1) = ℋ)
    {Un : Config N (SequenceAverages.N0 S)} {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hUn : Un = (expMul (((SequenceAverages.a0 S : ℝ)) : ℂ) ℋ (Quad.move U' v).U).gauge u) :
    ∑ Y ∈ Cubes.domains (scaleCells S n), weightedPot O (Quad.move U' v) g A w Y =
      -actionW w Un + actionW (n := SequenceAverages.N0 S) w (Quad.move U' v).U := by
  have hT := fun i (hi : i ∈ cubeTerms hj.le) =>
    (⟨isConn_of_mem_cubeTerms hi, formReads_weightTerm w (Quad.move U' v).U i⟩ :
      Cubes.IsConn i.2 ∧ FormReads i.dom (weightTerm S n mw hmw' hC w (Quad.move U' v).U i))
  have h1 := sum_cauchyPot (O := O) (g := g) (A := A) (T := (cubeTerms hj.le).attach) (hS₀ := mem_stepSupp hj.le)
    (τ := fun i => layerCauchyTerm i.1 (hT i.1 i.2).1 (weightTerm S n mw hmw' hC w (Quad.move U' v).U i.1) (hT i.1 i.2).2)
    (U₁ := U') (v₁ := v) hκ (fun i _ => h.data i.1 i.2 (subset_univ _))
    (fun i _ p _ t _ => (analyticAt_actionW_expMul _ _ _ _).neg)
    (fun i _ k _ p hp => h.norm_constituent_le i.2 (subset_univ _) hp k)
  refine h1.trans ?_
  refine (Finset.sum_attach (cubeTerms hj.le) fun i => weightTerm S n mw hmw' hC w (Quad.move U' v).U i
    (rangedField O (Quad.move U' v) g A i.hat (univ \ i.hat) fun _ => 1) -
      weightTerm S n mw hmw' hC w (Quad.move U' v).U i 0).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl fun i hi => congrArg
    (weightTerm S n mw hmw' hC w (Quad.move U' v).U i) (hone i hi)]
  refine (congrArg₂ (fun a b : ℂ => a - b) (sum_weightTerm hj.le w _ ℋ) (sum_weightTerm hj.le w _ 0)).trans ?_
  rw [hUn, actionW_gauge, sub_neg_eq_add]
  have e : expMul (((SequenceAverages.a0 S : ℝ)) : ℂ) (0 : Form1 N (SequenceAverages.N0 S)) (Quad.move U' v).U =
      (Quad.move U' v).U := by
    funext μ x
    show expU ((Complex.I * _) • (0 : Mat)) * _ = _
    have h5 : expU (0 : Mat) = 1 := Units.ext (by rw [expU_val, NormedSpace.exp_zero, Units.val_one])
    rw [smul_zero, h5, one_mul]
  rw [e]

end CoreLean.WilsonLoop

end
