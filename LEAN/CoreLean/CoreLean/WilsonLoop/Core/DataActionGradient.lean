module

public import CoreLean.AA2a
public import CoreLean.BGA2
public import CoreLean.RetainedSupportComplete
public import CoreLean.RetainedUnitCurrent
public import CoreLean.WilsonLoop.Core.DataAction
public import CoreLean.WilsonLoop.Core.SummationNumbers
public import CoreLean.WilsonLoop.Core.SupportedMinimalOrbit
public import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# Single-bond derivatives of the least action on a support

## Main definitions and statements

* `dataActionRadius` and `dataActionGradientBound` are the numbers of Core
  `eq:data-action-numbers`.
* `pow_three_mul_norm_gradAction_le` and
  `RetainedBackgroundDerivativeBounds.norm_pair1_le_sum_cells` give the current and
  pairing estimates with the full decay rate of `eq:background-derivative`.
* `RetainedSupportMovedMinimiserAt.norm_fderiv_dataAction_le` is `lem:data-action`(ii).
* `IsDataAction.mono` and `IsDataAction.of_retainedBaseReblock` are the changes of the parameters: a
  smaller polydisc, and from a reblocked sequence to the sequence.
* `RetainedVariationalProblemOnSupportAt.exists_dataAction` gives (i) and (ii) together
  with the numbers fixed before the sequence.

## Implementation notes

We use the supported chart, including its exterior move, without assuming a continuation.
We take a common background constant `B₆` covering the inner derivative, the full move and
`L³`.

The proof of `lem:data-action`(ii) asserts `a_j³ ‖J(U₀)(b)‖ ≤ α` on every bond `b` of a cell
`Δ(y)`, `y ∈ Γ_j`. The regularity of `U₀` gives this only on the bonds of `Ω_j`, and a bond
starting in `Δ(y)` can leave `Ω_j`. There we use the bound on `Ω_{j-1}`, which costs `L³`,
absorbed in the factor `1 + B₆` of the stated `C_G`. This is a gap of the source, recorded as
tentative: for `U(1)`, one bond with angle `θ`, `sin θ = α / (2L³)`, which leaves `Ω_1` from a
cell of `Γ_1`, is a regular configuration whose scaled current is `3α` on that bond and at most
`α / 2` on the bonds of `Ω_1`. The example refutes the justification of the step for regular
configurations. It does not refute the bound for the minimal configurations of the lemma.

## References

Core, `lem:current-expansion`, `thm:background-field`, `lem:support-moved-minimiser`,
`eq:layer-condition`, `lem:summation`, `lem:data-action`, `prop:free-data`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths PairConcrete WalkLocal
  BlockFormDirichlet RetainedGauge RetainedUnit WilsonLoop WalkFamilies
open scoped Matrix.Norms.L2Operator

variable {N L : ℕ} {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rows" => (LBond S → Mat)

/-- `r_⋆` of Core `eq:data-action-numbers`, with `c₆ = 1/(48√N)` and `C₈ = 1024N`. -/
def dataActionRadius (N L : ℕ) (Cd ε B₆ : ℝ) : ℝ :=
  min (Cd * ε) (min (1 / (48 * Real.sqrt N) / (L * B₆))
    (min (1 / (2 * (1024 * N) * (L : ℝ) ^ 4 * B₆)) (1 / (32 * B₆))))

/-- `C_G` of Core `eq:data-action-numbers`. -/
def dataActionGradientBound (L : ℕ) (B₆ δ₂ : ℝ) : ℝ :=
  max 1 (16 * B₆ * (1 + B₆) * summationC1 L (1 / 2) δ₂)

theorem dataActionRadius_pos [NeZero N] (hL : 0 < L) {Cd ε B₆ : ℝ}
    (hd : 0 < Cd) (he : 0 < ε) (hb : 0 < B₆) : 0 < dataActionRadius N L Cd ε B₆ := by
  have hN := NeZero.pos N
  unfold dataActionRadius
  positivity

theorem one_le_dataActionGradientBound (L : ℕ) (B₆ δ₂ : ℝ) :
    1 ≤ dataActionGradientBound L B₆ δ₂ := le_max_left _ _

/-- Absorb the nonlinear current remainder after changing units from the previous layer
(Core `eq:current-remainder`, `eq:data-action-numbers`). -/
private theorem scaled_remainder_le {s v ρ α : ℝ} (hs : 0 < s) (hv : 0 < v)
    (hL : (1 : ℝ) ≤ L) (hvs : v ≤ L * s) (hα : 0 ≤ α) (hρ : 0 ≤ ρ) (h₁ : ρ ≤ 1)
    (hsmall : 2 * (1024 * N) * (L : ℝ) ^ 4 * ρ ≤ 1) :
    v ^ 3 * (512 * N * ((3 * ρ * ρ + 3 * ρ * α + ρ ^ 3) / s ^ 3)) ≤ α + ρ := by
  have h : 2 * (1024 * N) * (L : ℝ) ^ 3 * ρ ≤ 1 :=
    le_trans (by gcongr; norm_num) hsmall
  calc
    _ ≤ (L * s) ^ 3 * (512 * N * (4 * ρ * (α + ρ) / s ^ 3)) := by
      gcongr
      nlinarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg ρ), mul_nonneg hρ hα]
    _ = (2 * (1024 * N) * (L : ℝ) ^ 3 * ρ) * (α + ρ) := by field_simp; ring
    _ ≤ α + ρ := mul_le_of_le_one_left (by positivity) h

/-! ### The current on active bonds -/

variable [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {hG : G.LieInput} {W : Set (Site (SequenceAverages.N0 S))}
  {U : Config N (SequenceAverages.N0 S)} {α : ℝ}

/-- All corners of a current stencil at an active bond lie on the support, including
the degenerate stencil with equal directions used by `current_remainder_on_stencil`. -/
private theorem stencil_in_support (hW : SupportCollar S W) {μ : Fin 4} {x : Fine}
    (hx : (μ, x) ∈ supportInteriorBonds S) (ν : Fin 4) (y : Fine)
    (hy : y ∈ ({x, x - unit _ ν} : Finset Fine)) : PlaqIn W ν μ y := by
  have ha := a0_pos S
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have h (z : Fine) (hz : dist (S.ef z) (S.ef x) ≤ 2 * a0 S) : z ∈ W := by
    have h₃ : 3 * a0 S ≤ 2 * sp S.L S.k 1 := by
      change 3 * a0 S ≤ 2 * ((S.L : ℝ) ^ 1 * a0 S)
      rw [pow_one]
      nlinarith
    rcases hx with h | h
    · exact hW z _ (S.mem_toDomSeq_Ω.mp h) (by linarith)
    · apply hW z _ (S.mem_toDomSeq_Ω.mp h)
      refine (dist_triangle _ (S.ef x) _).trans ?_
      rw [dist_comm (S.ef x)]
      linarith [support_neighbor_dist S x μ]
  obtain ⟨h₀, h₁, h₂, h₃⟩ := current_stencil_in_ball x μ ν hy
  exact ⟨h _ h₀, h _ h₁, h _ h₂, h _ h₃⟩

/-- Pointwise estimate of the moved current with the differential of the exponential
in Core `lem:data-action`(ii). This is the local current estimate for
`lem:data-action-third` and `lem:box-shells-action`(II).
At the base, `lem:data-action-derivatives`(i) uses the actual current in each cell. -/
theorem pow_three_mul_norm_gradAction_le (hW : SupportCollar S W) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : LatticeKappa.IsGField G U) (hreg : RetainedBaseFieldBounds hG W U α)
    (hα : 0 ≤ α) (hαs : α ≤ 1 / (48 * Real.sqrt N))
    {A : Forms} (hA : ∀ μ x, A μ x ∈ G.lieC) {ρ : ℝ} (hb : backgroundFieldNorm U A ≤ ρ)
    (hρs : ρ ≤ 1 / (48 * Real.sqrt N)) (hρ₁ : ρ ≤ 1 / 32)
    (hsmall : 2 * (1024 * N) * (S.L : ℝ) ^ 4 * ρ ≤ 1)
    (μ : Fin 4) (x : Fine) (hx : (μ, x) ∈ supportInteriorBonds S) :
    vectorBlockSpacing S x ^ 3 * ‖gradAction (aC S) hG U A μ x‖ ≤
      2 * ((S.L : ℝ) ^ 3 * α + ρ + (α + ρ)) := by
  let j := S.toDomSeq.sc x
  let s := sp S.L S.k (j - 1)
  let v := vectorBlockSpacing S x
  have hv := vectorBlockSpacing_pos S x
  have hs : 0 < s := Lattices.sp_pos S.Lpos _
  have hvs : v ≤ S.L * s := by
    rw [show v = sp S.L S.k j from vectorBlockSpacing_eq_sp S x, ← SeqDom.sp_succ]
    exact S.sp_mono (by omega)
  have h₀ : a0 S ≤ s := by simpa [sp, a0, s] using S.sp_mono (Nat.zero_le (j - 1))
  have hρ := (backgroundFieldNorm_nonneg U A).trans hb
  have hlocal (ν : Fin 4) (y : Fine) (hy : y ∈ ({x, x - unit _ ν} : Finset Fine)) :
      PlaqIn (W ∩ S.toDomSeq.Ω (j - 1)) ν μ y := by
    obtain ⟨a, b, c, d⟩ := stencil_in_support hW hx ν y hy
    obtain ⟨p, q, r, t⟩ := current_stencil_in_previous_domain hRM (S.toDomSeq.sc_le x)
      (S.ef_mem_sc x) μ ν hy
    exact ⟨⟨a, S.mem_toDomSeq_Ω.mpr p⟩, ⟨b, S.mem_toDomSeq_Ω.mpr q⟩,
      ⟨c, S.mem_toDomSeq_Ω.mpr r⟩, ⟨d, S.mem_toDomSeq_Ω.mpr t⟩⟩
  obtain ⟨hp, hj⟩ := hreg (j - 1) ((Nat.sub_le _ _).trans (S.toDomSeq.sc_le x))
  have hrem := current_remainder_on_stencil hG G.isClosed_mats G.isConnected_carrier U A
    _ x μ hA h₀ hα hρ hρ hαs hρs hU hlocal (fun i k y _ ↦ hp i k y)
    (fun i y hy ↦ (le_div_iff₀' hs).mpr
      ((mul_norm_le_backgroundFieldNorm (sp_le_vectorBlockSpacing S hy.2) i).trans hb))
    (fun i k y hy ↦ (le_div_iff₀' (sq_pos_of_pos hs)).mpr
      ((sq_mul_norm_Dfw_le_backgroundFieldNorm hs.le (sp_le_vectorBlockSpacing S hy.2)
        i k).trans hb))
  have hr := (mul_le_mul_of_nonneg_left hrem (pow_pos hv 3).le).trans
    (scaled_remainder_le hs hv (by exact_mod_cast S.Lpos) hvs hα hρ (by linarith) hsmall)
  obtain ⟨hx₀, hxμ, _⟩ := hlocal μ x (Finset.mem_insert_self _ _)
  have hj₀ := hj μ x hx₀ hxμ (support_active_current_inside S hW μ x hx)
  change ‖current (aC S) hG U μ x‖ ≤ α / s ^ 3 at hj₀
  have hj' : v ^ 3 * ‖current (aC S) hG U μ x‖ ≤ (S.L : ℝ) ^ 3 * α := by
    exact (mul_le_mul (pow_le_pow_left₀ hv.le hvs 3) hj₀ (norm_nonneg _)
      (by positivity)).trans_eq (by field_simp)
  have hd := (pow_three_mul_norm_Ds2_D1_le_backgroundFieldNorm hv.le le_rfl μ).trans hb
  let J := current (aC S) hG (expMul (aC S) A U) μ x
  have hJ : v ^ 3 * ‖J‖ ≤ (S.L : ℝ) ^ 3 * α + ρ + (α + ρ) := by
    rw [← expMul_eq_moveC] at hr
    have ht := norm_sub_norm_le (J - current (aC S) hG U μ x) (Ds2 (aC S) U (D1 (aC S) U A) μ x)
    have ht' := norm_sub_norm_le J (current (aC S) hG U μ x)
    have hv₃ := (pow_pos hv 3).le
    unfold J v at *
    linarith only [hr, hd, hj', mul_le_mul_of_nonneg_left ht hv₃,
      mul_le_mul_of_nonneg_left ht' hv₃]
  let Z := -((Complex.I * aC S) • A μ x)
  have hz : ‖Z‖ ≤ 1 / 32 := by
    rw [show Z = -(Complex.I • (aC S • A μ x)) by rw [smul_smul],
      norm_neg, norm_smul, Complex.norm_I, one_mul, RetainedSmallField.norm_aC_smul]
    exact (mul_norm_le_backgroundFieldNorm (a0_le_vectorBlockSpacing S x) μ).trans (hb.trans hρ₁)
  have he : ‖Eop Z‖ ≤ 2 := by
    have h := norm_Eop_sub_one_le (Z := Z) (by linarith)
    have h1 : ‖(1 : Mat →L[ℂ] Mat)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith only [h, hz, h1, norm_sub_norm_le (Eop Z) 1]
  calc
    _ ≤ v ^ 3 * (2 * ‖J‖) := mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm (Eop Z) J).trans
        (mul_le_mul_of_nonneg_right he (norm_nonneg _))) (pow_pos hv 3).le
    _ = 2 * (v ^ 3 * ‖J‖) := by ring
    _ ≤ _ := by gcongr

/-- Pair a single-row response with a current bounded by `E i x` in the units of its
cell. The sum keeps the full exponential and each bond's weight, as in the proof of
Core `lem:data-action`(ii) and the local estimates of `lem:data-action-third`,
`prop:box-denominator` and `lem:box-shells-action`(II). See `norm_pair1_le_sum_cells`
for `lem:data-action-derivatives`(i). -/
theorem RetainedBackgroundDerivativeBounds.norm_pair1_le_sum_bonds
    {K J : Forms} {c : LBond S} {δ₂ β b b' m : ℝ} {E : Fin 4 → Fine → ℝ}
    (hd : RetainedBackgroundDerivativeBounds U c δ₂ β b b' m K)
    (hz : ∀ i x, (i, x) ∉ supportInteriorBonds S → K i x = 0)
    (hJ : ∀ i x, (i, x) ∈ supportInteriorBonds S →
      vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ E i x)
    (hb : 0 ≤ b) (hm : 0 ≤ m) (he : ∀ i x, 0 ≤ E i x) :
    ‖pair1 (aC S) K J‖ ≤ ∑ i, ∑ y : Bp S, ∑ x ∈ blockC S y,
      b * E i x * Real.exp (-δ₂ * S.dF y.val (crd S 0 c.val.2.1)) * m / (aB S y) ^ 4 := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [pair0, UnitSchur.sum_cells (blockC S) (blockC_partition S)
    (fun x ↦ (aC S) ^ 4 * ntr (K i x * J i x))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x hx ↦ ?_)
  have hy : 0 < aB S y := pow_pos (by exact_mod_cast S.Lpos) _
  have ha := a0_pos S
  by_cases h : (i, x) ∈ supportInteriorBonds S
  case neg =>
    rw [hz i x h, zero_mul, show ntr (0 : Mat) = 0 by simp [ntr], mul_zero, norm_zero]
    have := he i x
    positivity
  have hK : vectorBlockSpacing S x * ‖K i x‖ ≤
      b * Real.exp (-δ₂ * S.dF y.val (crd S 0 c.val.2.1)) * m := by
    rw [vectorBlockSpacing_eq_sp, SFBounds.sc_of_mem_blk S y.2 hx]
    have hh := ((hd y).1 x (bc_eq_of_mem_blockC S y hx)).1
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i ↦ K i x) i)
      (Lattices.sp_pos S.Lpos _).le).trans
        ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (norm_nonneg _))).trans hh)
  have hprod := mul_le_mul hK (hJ i x h)
    (mul_nonneg (pow_pos (vectorBlockSpacing_pos S x) 3).le (norm_nonneg _)) (by positivity)
  rw [vectorBlockSpacing_of_mem S y hx] at hprod
  rw [norm_mul, norm_pow, aC, Complex.norm_real, Real.norm_of_nonneg ha.le,
    le_div_iff₀ (pow_pos hy 4)]
  calc
    _ ≤ (a0 S) ^ 4 * (‖K i x‖ * ‖J i x‖) * aB S y ^ 4 := by
      gcongr
      exact norm_ntr_le_mul _ _
    _ ≤ _ := by linarith only [hprod]

/-- **The cell estimate** in Core `lem:data-action-derivatives`(i), with `E y = α_y`.
The four powers of the spacing cancel against the cell cardinality. This step of
`lem:data-action`(ii) also enters `lem:data-action-third`, `prop:box-denominator` and
`lem:box-shells-action`(II). -/
theorem RetainedBackgroundDerivativeBounds.norm_pair1_le_sum_cells
    {K J : Forms} {c : LBond S} {δ₂ β b b' m : ℝ} {E : Bp S → ℝ}
    (hd : RetainedBackgroundDerivativeBounds U c δ₂ β b b' m K)
    (hz : ∀ i x, (i, x) ∉ supportInteriorBonds S → K i x = 0)
    (hJ : ∀ i x, (i, x) ∈ supportInteriorBonds S →
      vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ landauSiteWeight E x)
    (hb : 0 ≤ b) (hm : 0 ≤ m) (he : ∀ y, 0 ≤ E y) :
    ‖pair1 (aC S) K J‖ ≤
      4 * b * (∑ y : Bp S, E y * Real.exp (-δ₂ * S.dF y.val (crd S 0 c.val.2.1))) * m := by
  refine (hd.norm_pair1_le_sum_bonds (E := fun _ ↦ landauSiteWeight E) hz hJ hb hm
    (fun _ _ ↦ he _)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
    mul_assoc (4 : ℝ), mul_assoc (4 : ℝ)]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hy : 0 < aB S y := pow_pos (by exact_mod_cast S.Lpos) _
  have hw (x : Fine) (hx : x ∈ blockC S y) : landauSiteWeight E x = E y :=
    congrArg E (Subtype.ext (bc_eq_of_mem_blockC S y hx))
  rw [Finset.sum_congr rfl (g := fun _ ↦ b * E y *
    Real.exp (-δ₂ * S.dF y.val (crd S 0 c.val.2.1)) * m / (aB S y) ^ 4)
    (fun x hx ↦ by rw [hw x hx])]
  rw [Finset.sum_const, nsmul_eq_mul, card_blockC]
  field_simp

/-- Sum the cell bound of Core `lem:data-action`(ii) with a uniform current estimate,
using `lem:summation` at half the decay rate. -/
theorem RetainedBackgroundDerivativeBounds.norm_pair1_le
    {K J : Forms} {c : LBond S} {δ₂ β b b' m E : ℝ}
    (hd : RetainedBackgroundDerivativeBounds U c δ₂ β b b' m K)
    (hz : ∀ i x, (i, x) ∉ supportInteriorBonds S → K i x = 0)
    (hJ : ∀ i x, (i, x) ∈ supportInteriorBonds S → vectorBlockSpacing S x ^ 3 * ‖J i x‖ ≤ E)
    (hc : S.L ≤ S.R * S.L ^ S.mM) (hb : 0 ≤ b) (hm : 0 ≤ m) (he : 0 ≤ E) (hδ : 0 < δ₂)
    (hs : summationR1 S.L (1 / 2) δ₂ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) :
    ‖pair1 (aC S) K J‖ ≤ 4 * (b * m * E * summationC1 S.L (1 / 2) δ₂) := by
  let q : Bp S := ⟨crd S 0 c.val.2.1, (retained_background_start S hc c).1⟩
  have hsum : ∑ y : Bp S, Real.exp (-δ₂ * S.dF y.val q.val) ≤ summationC1 S.L (1 / 2) δ₂ := by
    refine le_trans (b := ∑ y : Bp S, Real.exp (-(1 / 2 * δ₂ * S.dF q.val y.val))) ?_ ?_
    · refine Finset.sum_le_sum fun y _ ↦ Real.exp_le_exp.mpr ?_
      rw [S.dF_comm]
      nlinarith [S.dF_nonneg q.val y.val]
    rw [Finset.sum_coe_sort (SmallFieldBlocks.detB S.toDomSeq)
      (fun y ↦ Real.exp (-(1 / 2 * δ₂ * S.dF q.val y)))]
    exact S.summation_fine (by norm_num : (0 : ℝ) < 1 / 2) hδ hs q.property
  refine (hd.norm_pair1_le_sum_cells (E := fun _ ↦ E) hz hJ hb hm (fun _ ↦ he)).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum he) (by positivity : 0 ≤ 4 * b)) hm).trans_eq (by ring)

variable {Ω : Set (Tor (ellT S.L S.mT))} {hΩ : S.IsWide Ω}
  {V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {D : Form1 N (SequenceAverages.N0 S) → retainedLayerBonds S Ω → (Matrix (Fin N) (Fin N) ℂ)}
  {F : lieForms (n := SequenceAverages.N0 S) hG → Form1 N (SequenceAverages.N0 S)}

omit [NeZero N] in
private theorem norm_row_eq_of_single_bond {c : LBond S} {δ : Rows}
    (hsupp : ∀ d ≠ c, δ d = 0) : ‖δ‖ = ‖δ c‖ := by
  classical
  have e : δ = Pi.single c (δ c) := by
    funext d
    by_cases h : d = c
    · subst d
      simp
    · rw [hsupp d h, Pi.single_eq_of_ne h]
  exact (congrArg norm e).trans (Pi.norm_single _)

/-- Core `lem:data-action-derivatives`(i). Any upper bounds `E y` for the scaled
current on the active bonds of each cell work, in particular the cell suprema
`α_y`. At zero the differential of the exponential contributes no loss. -/
theorem RetainedSupportMovedMinimiserAt.norm_fderiv_dataAction_zero_le
    {r a C δ₂ β b b' : ℝ} {E : Bp S → ℝ}
    (h : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V D F r a C)
    (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ₂ β b b')
    (hΩW : S.ef ⁻¹' Ω ⊆ W) (hW : SupportCollar S W) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : LatticeKappa.IsGField G U) (hr : 0 < r) (hb : 0 ≤ b)
    (he : ∀ y, 0 ≤ E y)
    (hJ : ∀ i x, (i, x) ∈ supportInteriorBonds S →
      vectorBlockSpacing S x ^ 3 * ‖current (aC S) hG U i x‖ ≤ landauSiteWeight E x)
    {c : LBond S} (hc : 0 < c.scale) {δ : Rows}
    (hδ : ∀ d, δ d ∈ G.lieC) (hsupp : ∀ d ≠ c, δ d = 0) :
    ‖fderiv ℂ (dataAction W U (retainedSupportMovedForm hG W Ω hΩ U V D F)) 0 δ‖ ≤
      4 * b * (∑ y : Bp S, E y * Real.exp (-δ₂ * S.dF y.val (crd S 0 c.val.2.1))) * ‖δ c‖ := by
  have h0 : ∀ d, (0 : Rows) d ∈ G.lieC := fun _ ↦ (G.lieCSubmodule hG).zero_mem
  have hn : ‖(0 : Rows)‖ < r := by simpa using hr
  obtain ⟨hk, hz, hd⟩ := h.fderiv_movedForm_of_scale_pos hi hΩW hRM h0 hn
    (by simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)) hc hδ hsupp
  obtain ⟨ha, hA, _⟩ := h.2.2 0 hn h0
  have hE : Eop (0 : Mat) = 1 := sub_eq_zero.mp (norm_le_zero_iff.mp
    (by simpa using norm_Eop_sub_one_le (Z := (0 : Mat)) (by simp)))
  have hg : gradAction (aC S) hG U 0 = current (aC S) hG U := by
    funext i x
    simp [gradAction, hE]
  rw [fderiv_dataAction hG hW (fun μ x ↦ G.carrier_le_complexified (hU μ x)) ha hA δ hk hz,
    h.1, hg, ← norm_row_eq_of_single_bond hsupp]
  exact hd.norm_pair1_le_sum_cells hz hJ hb (norm_nonneg _) he

/-- The derivative on one positive bond above layer zero, on the entire closed
polydisc of Core `lem:data-action`(ii), `eq:data-action-numbers`. The Core bounds the scaled
current of the base by `α` on every bond of a cell `Δ(y)`, `y ∈ Γ_j`, but `eq:plaquette-regular`
gives this only on the bonds of `Ω_j`, which a bond starting in `Δ(y)` can leave (a tentative gap
of the source, see the implementation notes). We use the bound on the previous domain, which
costs a factor `L³`, absorbed by choosing `B₆ ≥ L³`. The constant `C_G` is that of the Core. -/
theorem RetainedSupportMovedMinimiserAt.norm_fderiv_dataAction_le
    {r a C δ₂ β b b' Cd ε B₆ : ℝ}
    (h : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V D F r a C)
    (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ₂ β b b')
    (hΩW : S.ef ⁻¹' Ω ⊆ W) (hW : SupportCollar S W) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : LatticeKappa.IsGField G U) (hreg : RetainedBaseFieldBounds hG W U α)
    (hα : 0 ≤ α) (hαs : α ≤ 1 / (48 * Real.sqrt N))
    (hb : 0 ≤ b) (hbC : b ≤ C) (hC : C ≤ B₆) (hL : (S.L : ℝ) ^ 3 ≤ B₆)
    (hδ₂ : 0 < δ₂) (hs : summationR1 S.L (1 / 2) δ₂ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr : Cd * ε < r) {B : Rows}
    (hB : B ∈ rowPolydiscC G (LBond S) (dataActionRadius N S.L Cd ε B₆))
    {c : LBond S} (hc : 0 < c.scale) {δ : Rows}
    (hδ : ∀ d, δ d ∈ G.lieC) (hsupp : ∀ d ≠ c, δ d = 0) :
    ‖fderiv ℂ (dataAction W U (retainedSupportMovedForm hG W Ω hΩ U V D F)) B δ‖ ≤
      dataActionGradientBound S.L B₆ δ₂ * (α + ‖B‖) * ‖δ c‖ := by
  have hl : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hN := NeZero.pos N
  have hbp : 0 < B₆ := lt_of_lt_of_le (by positivity) hL
  obtain ⟨h₀, h₁, h₂, h₃⟩ := show ‖B‖ ≤ Cd * ε ∧ _ ∧ _ ∧ _ by
    simpa only [dataActionRadius, le_min_iff] using hB.2
  have hnr := h₀.trans_lt hr
  have hρ₁ : B₆ * ‖B‖ ≤ 1 / 32 := by
    linarith only [(le_div_iff₀ (by positivity)).mp h₃]
  have hρs : B₆ * ‖B‖ ≤ 1 / (48 * Real.sqrt N) := by
    have ht := (le_div_iff₀ (by positivity)).mp h₁
    nlinarith only [ht, mul_le_mul_of_nonneg_right hl (show 0 ≤ B₆ * ‖B‖ by positivity)]
  have hsmall : 2 * (1024 * N) * (S.L : ℝ) ^ 4 * (B₆ * ‖B‖) ≤ 1 := by
    linarith only [(le_div_iff₀ (by positivity)).mp h₂]
  have ht : C * ‖B‖ < Real.log 2 := by
    linarith only [mul_le_mul_of_nonneg_right hC (norm_nonneg B), hρ₁, Real.log_two_gt_d9]
  obtain ⟨hk, hz, hd⟩ := h.fderiv_movedForm_of_scale_pos hi hΩW (by omega) hB.1 hnr ht hc hδ hsupp
  obtain ⟨ha, hA, _, _, _, hbound, _⟩ := h.2.2 B hnr hB.1
  rw [fderiv_dataAction hG hW (fun μ x ↦ G.carrier_le_complexified (hU μ x)) ha hA δ hk hz]
  have hJ := pow_three_mul_norm_gradAction_le hW hRM hU hreg hα hαs hA
    (hbound.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg B))) hρs hρ₁ hsmall
  have hm := (norm_row_eq_of_single_bond hsupp).le
  have he : 2 * ((S.L : ℝ) ^ 3 * α + B₆ * ‖B‖ + (α + B₆ * ‖B‖)) ≤
      4 * (1 + B₆) * (α + ‖B‖) := by
    nlinarith [mul_le_mul_of_nonneg_right hL hα, norm_nonneg B]
  have hc₁ := summationC1_nonneg S.L (1 / 2) δ₂
  refine (hd.norm_pair1_le hz hJ (by omega) hb (norm_nonneg _) (by positivity) hδ₂ hs).trans ?_
  calc
    _ ≤ 4 * (B₆ * ‖δ c‖ * (4 * (1 + B₆) * (α + ‖B‖)) * summationC1 S.L (1 / 2) δ₂) := by
      gcongr
      exact hbC.trans hC
    _ = 16 * B₆ * (1 + B₆) * summationC1 S.L (1 / 2) δ₂ * (α + ‖B‖) * ‖δ c‖ := by ring
    _ ≤ _ := by unfold dataActionGradientBound; gcongr; exact le_max_right _ _

/-- Core `lem:data-action`(i)–(ii) for the background `φ` at a supported base, including
the real identification with the minimum for *every* representative of the moved orbit. -/
structure IsDataAction (hG : G.LieInput) (W : Set Fine) (U : Cfg) (V : LBond S → Matˣ)
    (a α r C : ℝ) (φ : Rows → Forms) : Prop where
  /-- The action increment vanishes at the base. -/
  zero : dataAction W U φ 0 = 0
  /-- Holomorphy holds on a neighbourhood of each point of the closed polydisc. -/
  analytic : AnalyticOnNhd ℂ (dataAction W U φ) (rowPolydiscC G (LBond S) r)
  /-- Real data admit a minimiser, and every such representative gives this increment. -/
  real : ∀ B ∈ rowPolydisc G (LBond S) r,
    let M := SupportedMinimalField S hG W a (retainedBackgroundMovedData V B)
    (∃ X, M X) ∧ ∀ X, M X → dataAction W U φ B =
      ((supportAction S W X - supportAction S W (restrictSupport S W U) : ℝ) : ℂ)
  /-- The single-bond estimate above scale zero, including complex directions. -/
  gradient : ∀ B ∈ rowPolydiscC G (LBond S) r, ∀ c : LBond S, 0 < c.scale →
    ∀ δ : Rows, (∀ d, δ d ∈ G.lieC) → (∀ d ≠ c, δ d = 0) →
      ‖fderiv ℂ (dataAction W U φ) B δ‖ ≤ C * (α + ‖B‖) * ‖δ c‖

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- The restriction of `lem:data-action`(i)–(ii) to a smaller polydisc. -/
theorem IsDataAction.mono {W : Set Fine} {U : Cfg} {V : LBond S → Matˣ} {a α r r' C : ℝ}
    {φ : Rows → Forms} (h : IsDataAction hG W U V a α r C φ) (hr : r' ≤ r) :
    IsDataAction hG W U V a α r' C φ where
  zero := h.zero
  analytic := h.analytic.mono (rowPolydiscC_mono hr)
  real B hB := h.real B (rowPolydisc_mono hr hB)
  gradient B hB := h.gradient B (rowPolydiscC_mono hr hB)

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- The chart of `lem:data-action` on a reblocked sequence is one on the sequence. -/
theorem IsDataAction.of_retainedBaseReblock {m : ℕ} {hm : m ≤ S.mM} {hc : RetainedBaseCells S m}
    {W : Set Fine} {U : Cfg} {V : LBond S → Matˣ} {a α r C : ℝ}
    {φ : (LBond S → Mat) → Forms}
    (h : IsDataAction (S := retainedBaseReblock S m hm hc) hG W U V a α r C φ) :
    IsDataAction hG W U V a α r C φ where
  zero := h.zero
  analytic := h.analytic
  real := h.real
  gradient := h.gradient

/-- Core `lem:data-action`(i)–(ii) from the supported chart on a single sequence. -/
theorem RetainedSupportMovedMinimiserAt.isDataAction
    {r a C δ₂ β b b' Cd ε B₆ : ℝ}
    (h : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V D F r a C)
    (hi : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ₂ β b b')
    (hΩW : S.ef ⁻¹' Ω ⊆ W) (hW : SupportCollar S W) (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (hU : SupportedMinimalField S hG W a V (restrictSupport S W U))
    (hu : LatticeKappa.IsGField G U) (hreg : RetainedBaseFieldBounds hG W U α)
    (hα : 0 ≤ α) (hαs : α ≤ 1 / (48 * Real.sqrt N))
    (hb : 0 ≤ b) (hbC : b ≤ C) (hC : C ≤ B₆) (hL : (S.L : ℝ) ^ 3 ≤ B₆)
    (hδ₂ : 0 < δ₂) (hs : summationR1 S.L (1 / 2) δ₂ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hr : Cd * ε < r) :
    IsDataAction hG W U V a α (dataActionRadius N S.L Cd ε B₆) (dataActionGradientBound S.L B₆ δ₂)
      (retainedSupportMovedForm hG W Ω hΩ U V D F) := by
  have hRr : dataActionRadius N S.L Cd ε B₆ < r := (min_le_left _ _).trans_lt hr
  refine ⟨dataAction_zero W U h.1, ?_, ?_, ?_⟩
  · exact fun B hB ↦ analyticAt_dataAction _ _ (h.2.2 B (hB.2.trans_lt hRr) hB.1).1
  · exact fun B hB ↦ h.dataAction_eq hU hB.1 (hB.2.trans_lt hRr)
  intro B hB c hc δ hδ hsupp
  exact h.norm_fderiv_dataAction_le hi hΩW hW hRM hu hreg hα hαs hb hbC hC hL hδ₂ hs hr hB
    hc hδ hsupp

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- Enlarge the common bound for the fluctuation and its derivatives in Core
`thm:background-field`(ii),(iv), keeping the Hölder constant unchanged. -/
theorem RetainedSupportedInnerBackgroundAt.mono_bound {r δ₂ β b b' B₆ : ℝ}
    (h : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ₂ β b b')
    (hb : b ≤ B₆) : RetainedSupportedInnerBackgroundAt hG Ω U V D F r δ₂ β B₆ b' := by
  refine ⟨h.1, fun B hBL hB ↦ ?_⟩
  obtain ⟨ha, hp, hg, hn, hd⟩ := h.2 B hBL hB
  refine ⟨ha, hp, hg, hn.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)), ?_⟩
  intro c Δ hΔ hs y
  obtain ⟨hx, hζ⟩ := hd c Δ hΔ hs y
  refine ⟨fun x he ↦ ?_, hζ⟩
  obtain ⟨h₁, h₂⟩ := hx x he
  exact ⟨h₁.trans (by gcongr), h₂.trans (by gcongr)⟩

omit [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- Enlarge the bound of Core `eq:background-bounds` on the full supported move
(`lem:support-moved-minimiser`). -/
theorem RetainedSupportMovedMinimiserAt.mono_bound {r a C B₆ : ℝ}
    (h : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V D F r a C)
    (hC : C ≤ B₆) : RetainedSupportMovedMinimiserAt hG W Ω hΩ U V D F r a B₆ := by
  unfold RetainedSupportMovedMinimiserAt at h ⊢
  gconvert h

/-- The numbers and conclusion of Core `lem:data-action` on the supported grid, keeping
a property `Q` of the inner chart. This lets the expansion use the same fluctuation as
the gradient. The last real parameter in the list of constants is the constraint bound. -/
def DataActionOnSupports (hG : G.LieInput) (L m₁ R₁ R₂ : ℕ) (aV0 B₃ βb : ℝ)
    (Q : ℝ → RetainedSupportInnerChartProperty hG) : Prop :=
    ∃ Cd εₛ B₆ B₆' δ₂ ϱ Ccf : ℝ, 1 ≤ Cd ∧ 0 < εₛ ∧ 0 < B₆ ∧ 0 ≤ B₆' ∧ 0 < δ₂ ∧
      0 < dataActionRadius N L Cd εₛ B₆ ∧ 1 ≤ dataActionGradientBound L B₆ δ₂ ∧
    ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
      S.L * R₂ * S.L ^ m₁ ≤ S.L ^ S.mM → 27 ≤ S.R →
      ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ W : Set (Tor (ellT S.L S.mT)), RetainedSupportWideCollar S m₁ R₂ W →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    let Ω : Set (Tor (ellT T.L T.mT)) := retainedSupportInner S m₁ R₁ W
    let Wf := T.ef ⁻¹' W
    let R := dataActionRadius N L Cd εₛ B₆
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ εₛ → B₃ * ε ≤ 1 / (48 * Real.sqrt N) * (L : ℝ)⁻¹ ^ 2 →
    ∀ (V₀ : LBond T → Matˣ) (U₀ : SupportedConfig T Wf N),
      (∀ c, V₀ c ∈ G.carrier) → SupportedRegularData T Wf V₀ ε →
      SupportedMinimalField T hG Wf aV0 V₀ U₀ →
      let U := supportedConfigValue T Wf U₀
      ∃ (hΩ : T.IsWide Ω) (D : Form1 N (SequenceAverages.N0 T) → retainedLayerBonds T Ω → Mat)
        (F : lieForms (n := SequenceAverages.N0 T) hG → Form1 N (SequenceAverages.N0 T)) (r : ℝ),
        R < r ∧ RetainedSupportMovedMinimiserAt hG Wf Ω hΩ U V₀ D F r aV0 B₆ ∧
        RetainedSupportedInnerBackgroundAt hG Ω U V₀ D F r δ₂ βb B₆ B₆' ∧
        Q Ccf T Ω U V₀ D F r ∧
        IsDataAction hG Wf U V₀ aV0 (B₃ * ε) R (dataActionGradientBound L B₆ δ₂)
          (retainedSupportMovedForm hG Wf Ω hΩ U V₀ D F)

/-- The choice of the numbers in Core `eq:data-action-numbers` preserves the inner
chart property in the supported background theorem. -/
theorem RetainedVariationalProblemOnSupportAt.exists_dataAction_of_closedChart
    {m₁ R₁ R₂ : ℕ} {ρ cBox BBox aV0 aV1 B₃ βb : ℝ}
    (h : RetainedVariationalProblemOnSupportAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ βb)
    (hL : 0 < L) (hR₂ : 4 * L ≤ R₂) (hB₃ : 0 ≤ B₃)
    {Q : ℝ → RetainedSupportInnerChartProperty hG} {Cd Cd' δMax Ccf : ℝ}
    (hd : 1 ≤ Cd) (hd' : 1 + 4 * Cd ≤ Cd')
    (hclosed : RetainedSupportMovedClosedChartAtScales hG L m₁ R₁ R₂ aV0 aV1 Cd Cd' βb δMax
      (Q Ccf)) :
    DataActionOnSupports hG L m₁ R₁ R₂ aV0 B₃ βb Q := by
  obtain ⟨ac, r, C, b, b', δ₂, ϱ, hac, hac', hr, hb, hb', hbC, hδ, _, hchart⟩ := hclosed
  let B₆ := max C ((L : ℝ) ^ 3)
  let εₛ := min (ac / Cd') (r / (2 * Cd))
  have hbp : 0 < B₆ := lt_max_of_lt_right (by positivity)
  have hd₀ : 0 < Cd := by linarith
  have hd₁ : 0 < Cd' := by linarith
  have he : 0 < εₛ := by unfold εₛ; positivity
  have hsmall : Cd * εₛ < r := by
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * Cd)).mp
      (min_le_right (ac / Cd') (r / (2 * Cd)))
    unfold εₛ
    linarith
  refine ⟨Cd, εₛ, B₆, b', δ₂, max ϱ (summationR1 L (1 / 2) δ₂), Ccf, hd, he, hbp, hb', hδ,
    dataActionRadius_pos hL hd₀ he hbp, one_le_dataActionGradientBound _ _ _, ?_⟩
  intro S hSL hm hM hR hϱ hw W hW T Ω Wf R ε hε hεs hα V₀ U₀ hV hReg hMin U
  have hec : Cd' * ε ≤ ac := (le_div_iff₀' hd₁).mp (hεs.trans (min_le_left _ _))
  obtain ⟨_, hΩ, D, F, hmoved, hi, hQ, _⟩ :=
    hchart S hSL hm hM hR (le_trans (le_max_left _ _) hϱ) hw W hW ε hε hec V₀ U₀ hV hReg hMin
  have hRr : R < r := (min_le_left _ _).trans_lt hsmall
  refine ⟨hΩ, D, F, r, hRr, hmoved.mono_bound (le_max_left _ _),
    hi.mono_bound (hbC.trans (le_max_left _ _)), hQ, ?_⟩
  have hTR : R₂ ≤ T.R := retained_background_reblocked_separation S hm hM
  have hRM : 4 * T.L ≤ T.R * T.L ^ T.mM :=
    ((show 4 * S.L ≤ R₂ by rwa [hSL]).trans hTR).trans
      (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hev : ε ≤ aV1 :=
    (le_mul_of_one_le_left hε (by linarith : 1 ≤ Cd')).trans (hec.trans hac')
  have hbase :=
    (h.core.minimalOrbitAt_reblock hSL hm hM hw hW hV hε hev hReg).regular_of_minimal hMin
  have hsum : summationR1 T.L (1 / 2) δ₂ ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by
    unfold T
    rw [retainedBaseReblock_R_mul_pow_mM, retainedBaseReblock_L]
    rw [← hSL] at hϱ
    exact (le_max_right _ _).trans hϱ
  have hαs : B₃ * ε ≤ 1 / (48 * Real.sqrt N) := by
    have hl : (1 : ℝ) ≤ L := by exact_mod_cast hL
    exact hα.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)))
  subst L
  have hu := supportedConfigValue_isGField T G Wf U₀ hbase.1
  have hu' : SupportedMinimalField T hG Wf aV0 V₀ (restrictSupport T Wf U) := by
    unfold U
    exact (support_config_restrict T Wf U₀).symm ▸ hMin
  have hsub : T.ef ⁻¹' Ω ⊆ Wf := Set.preimage_mono (retained_support_inner_subset S m₁ R₁ W)
  have hcollar := retained_support_test_collar T m₁ R₂ hW (by omega)
  exact RetainedSupportMovedMinimiserAt.isDataAction (S := T) (W := Wf) (Ω := Ω) (U := U)
    (B₆ := B₆) hmoved hi hsub hcollar hRM hu' hu hbase.2 (mul_nonneg hB₃ hε)
    hαs hb hbC (le_max_left _ _) (le_max_right _ _) hδ hsum hsmall

/-- **Least action on the support** (Core `lem:data-action`(i)–(ii)). The constants, including
the ball and the summability threshold, are selected before the domains. The hypotheses on
the grid and support are those of upstream's `RetainedSupportMovedClosedChartAtScales`.
The full and inner charts share `B₆` for `lem:data-action-third` and
`lem:data-action-derivatives`. We retain the inner reconstruction for `eq:data-expansion`.
Only `B₃ ≥ 0` and the `c₆ L⁻²` cap on `B₃ ε` are needed here. -/
theorem RetainedVariationalProblemOnSupportAt.exists_dataAction
    {m₁ R₁ R₂ : ℕ} {ρ cBox BBox aV0 aV1 B₃ βb : ℝ}
    (h : RetainedVariationalProblemOnSupportAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃ βb)
    (hL : 0 < L) (hR₂ : 4 * L ≤ R₂) (hB₃ : 0 ≤ B₃) :
    DataActionOnSupports hG L m₁ R₁ R₂ aV0 B₃ βb
      (RetainedSupportInnerPrincipalReconstruction hG) := by
  obtain ⟨_, _, _, _, hd, hd', _, _, _, _, _, hclosed⟩ := h.background
  exact h.exists_dataAction_of_closedChart hL hR₂ hB₃ hd hd' hclosed

end CoreLean.RetainedVariational
