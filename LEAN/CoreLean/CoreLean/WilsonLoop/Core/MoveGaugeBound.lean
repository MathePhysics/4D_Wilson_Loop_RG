module

public import CoreLean.RetainedBackgroundGauge
public import CoreLean.RetainedAdmissiblePrincipalSeries
public import CoreLean.RetainedGaugedBoundChart
public import CoreLean.WilsonLoop.Core.TrivialLandauBase

/-!
# The gauge transformation of a small complex gauged move — `lem:gauged-bound`

The gauged move `𝒢(A; U) = (e^{ia₀A}U)^g` (`DomainSeq.gaugedMove`, `DomainSeq.moveGauge`) is a total
function.  Its values have a meaning where the averages, the transports and the logarithms of the
site factors are in their open charts, upstream's `PrincipalAdmissibleTransformationAnalyticChart`.
Upstream has the charts for the transformation formed with the logarithm of the series
(`AdmissiblePairAt.open_charts`), for a regular field and a small form.  Here they are carried to
the principal logarithm and to the fields of the class `𝔘_W(α)`.  Moreover `g` is near `1`: on a
block of the scale `a_j` within a constant times `a_j sup |A|`, the supremum over the bonds of the
block, if the plaquettes of `U` in the block are small.

## Main statements

* `CoreLean.RetainedGauge.principalAdmissibleFactorData_agree`: the averages and the site factors
  formed with the two logarithms agree on a block.
* `CoreLean.RetainedGauge.AdmissibleTransformationAnalyticChart.principal`: the charts of the series
  logarithm are charts of the principal logarithm.
* `CoreLean.RetainedVariational.exists_principalAdmissibleTransformation_chart`: the admissible
  transformation of a small complex move is defined, and has values in `G^c`.
* `CoreLean.WilsonLoop.DomainSeq.exists_moveGauge_chart` (`lem:admissible-explicit`): the gauged
  move of a field of `𝔘_W(α)` by a small complex form is defined, and for a form with values in
  `𝔤^c` its gauge transformation has values in `G^c`; `exists_moveGauge_chart_of_plaqDev_le` is the
  form for a field of which only the plaquettes, not the current, are small.
* `CoreLean.WilsonLoop.DomainSeq.exists_moveGauge_mem`,
  `CoreLean.WilsonLoop.DomainSeq.exists_moveGauge_one_mem`: for a form with values in `𝔤` the gauge
  transformation has values in `G`; the case of the trivial field.
* `CoreLean.RetainedVariational.exists_move_of_move_chart`: the same on one block for a move of a
  small complex move of a regular field, with charts of any size.
* `CoreLean.RetainedVariational.exists_norm_principalAdmissibleTransformation_sub_one_le`,
  `CoreLean.WilsonLoop.DomainSeq.exists_norm_moveGauge_sub_one_le`: **`lem:gauged-bound`**, on
  upstream's lattice and on ours.

## Implementation notes

Upstream has `lem:gauged-bound` for the transformation formed with the logarithm of the series
(`RetainedGaugedBound.retained_gauged_bound`), at a field in the axial gauge on the block, as in the
Core.  Here it is for the transformation with the principal logarithm, of which `gaugedMove` is
made, and needs no gauge of `U`.  As there, the hypotheses are on one block: the field and the form
are extended from the block (`RetainedGaugedBound.exists_move_chart_extension`), and the estimates
of the averages of all orders (`admissiblePair_order_levels`) are applied to the extensions.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:gauged-bound`, `lem:admissible-explicit`,
  `eq:gauged-move`, `eq:site-factors`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths BlockPaths
  RelativeAverage PairConcrete RetainedInteriorParentChain SFBounds AxialReference
  Logarithm

variable {N : ℕ} [NeZero N] {S : SeqDom} {t : TransportRule}
  {U W : Config N (SequenceAverages.N0 S)} {p : BPt S}

/-- **The site factors and the normalised averages with the principal logarithm are those with the
logarithm of the series** at the points and the bonds of a determining block, if there the ratios of
the transports are in the ball of convergence.  Upstream's
`principalAdmissibleTransformation_eq_series_on_block` has this induction inside its proof. -/
theorem principalAdmissibleFactorData_agree
    (hSize : ∀ j < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j)
    (hratio : ∀ j < p.val.1, ∀ y : Site (nn (hS S) S.mT S.k (j + 1)),
      levelPoint S (j + 1) y ∈ S.Δy p.val → ∀ x : Pts (hS S),
      ‖((blockTransport t (admissibleFactorData S t U W j).1 (up (hS S) S.mT S.k j y) (hS S) x *
        (blockTransport t (averaged S U j) (up (hS S) S.mT S.k j y) (hS S) x)⁻¹ :
          (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1) :
    ∀ j ≤ p.val.1, (∀ y, levelPoint S j y ∈ S.Δy p.val →
        (principalAdmissibleFactorData S t U W j).2 y = (admissibleFactorData S t U W j).2 y) ∧
      AgreesOnDeterminingBlock S p j (principalAdmissibleFactorData S t U W j).1
        (admissibleFactorData S t U W j).1 := by
  -- each configuration is the average of `W`, transformed by the inverse of the site factors
  have hgauge (log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ) (j : ℕ)
      (hj : j ≤ S.k) :
      (admissibleFactorDataWith S t log U W j).1 =
        (averaged S W j).gauge (fun z ↦ ((admissibleFactorDataWith S t log U W j).2 z)⁻¹) := by
    rw [averaged_eq_gauge_factorDataWith S t log U W j hj]
    funext μ z
    simp only [Config.gauge, _root_.inv_inv]
    group
  have hfield (j : ℕ) (hj : j ≤ p.val.1)
      (h : ∀ y, levelPoint S j y ∈ S.Δy p.val →
        (principalAdmissibleFactorData S t U W j).2 y = (admissibleFactorData S t U W j).2 y) :
      AgreesOnDeterminingBlock S p j (principalAdmissibleFactorData S t U W j).1
        (admissibleFactorData S t U W j).1 := by
    intro μ z hz hz'
    have h₂ := hgauge (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) j (hj.trans p.property.1)
    rw [admissibleFactorDataWith_series] at h₂
    rw [hgauge _ j (hj.trans p.property.1), h₂]
    simp only [Config.gauge, h z hz, h _ hz']
  suffices h : ∀ j ≤ p.val.1, ∀ y, levelPoint S j y ∈ S.Δy p.val →
      (principalAdmissibleFactorData S t U W j).2 y = (admissibleFactorData S t U W j).2 y from
    fun j hj ↦ ⟨h j hj, hfield j hj (h j hj)⟩
  intro j
  induction j with
  | zero => exact fun _ _ _ ↦ rfl
  | succ j ih =>
    intro hj y hy
    have hjp := Nat.lt_of_succ_le hj
    have hz : levelPoint S j (up (hS S) S.mT S.k j y) ∈ S.Δy p.val := by
      rwa [levelPoint_up S (hjp.trans_le p.property.1)]
    have hT := blockTransport_congr_on_block t (hSize j hjp) fun μ w hw hw' ↦
      hfield j hjp.le (ih hjp.le) μ w (bm_mem_determining_block S p hjp y hy w hw)
        (bm_mem_determining_block S p hjp y hy _ hw')
    change _ * principalAdmissibleStepFactor S t U j _ y = _ * admissibleStepFactor S t U j _ y
    rw [ih hjp.le _ hz, ← principalAdmissibleStepFactor_eq_series S t U j _ y (hratio j hjp y hy)]
    simp only [admissibleStepFactorWith, hT]

/-- **The charts of the series logarithm are charts of the principal logarithm**: where the
averages, the transports and the site factors of the admissible transformation are in their charts,
so are those of the transformation formed with the principal logarithm. -/
theorem AdmissibleTransformationAnalyticChart.principal
    (h : AdmissibleTransformationAnalyticChart S t U W p) :
    PrincipalAdmissibleTransformationAnalyticChart S t U W p := by
  have hSize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1))
  intro j hj
  have hF := (principalAdmissibleFactorData_agree hSize
    (fun i hi y hy x ↦ (h i hi).2.2.2.2.2.2 y hy x) j hj.le).2
  have hb (y) (hy : levelPoint S (j + 1) y ∈ S.Δy p.val) (μ) (z)
      (hz : Bm (up (hS S) S.mT S.k j y) (hS S) z)
      (hz' : Bm (up (hS S) S.mT S.k j y) (hS S) (z + unit _ μ)) :
      (principalAdmissibleFactorData S t U W j).1 μ z = (admissibleFactorData S t U W j).1 μ z :=
    hF μ z (bm_mem_determining_block S p hj y hy z hz) (bm_mem_determining_block S p hj y hy _ hz')
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h j hj
  refine ⟨h₁, h₂, fun μ y hy hy' ↦ ?_, h₄.toOpenChart, h₅.toOpenChart, ?_, fun y hy x ↦ ?_⟩
  · have hm (z) (hz : Bm (up (hS S) S.mT S.k j y) (hS S) z ∨
        Bp (up (hS S) S.mT S.k j y) (hS S) μ z) : levelPoint S j z ∈ S.Δy p.val :=
      hz.elim (bm_mem_determining_block S p hj y hy z) fun hz ↦
        bm_mem_determining_block S p hj (y + unit _ μ) hy' z
          (bp_is_next_bm S (hj.trans_le p.property.1) (hSize j hj) y μ z hz)
    exact (loopsGood_local (hSize j hj) fun ν z hz hz' ↦ hF ν z (hm z hz) (hm _ hz')).2
      (h₃ μ y hy hy')
  · refine BlockTransportChart.toOpenChart S t p j _ fun y hy ↦ ?_
    have h₆ := h₆ y hy
    cases t with
    | axial => trivial
    | mean => exact (goodAt_local (hSize j hj) (hb y hy)).2 h₆
  · have := h₇ y hy x
    rw [← blockTransport_congr_on_block t (hSize j hj) (hb y hy)] at this
    exact principalLog_domain_of_norm_lt_one this

end CoreLean.RetainedGauge

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedAdmissiblePair WalkLocal
  PairConcrete RelativeAverage

variable {N : ℕ} [NeZero N]

/-- **The admissible transformation of a small complex move is defined**, on a sequence of domains:
there is a number `ρ > 0`, depending on `G` and the block size only, such that for a gauge field `U`
with small plaquettes on the determining blocks and a form `A` with `a_j |A| ≤ ρ` at the scale
`a_j`, the averages, the transports and the logarithms in the transformation of `e^{ia₀A}U` relative
to `U` are in their open charts, and it has values in `G^c` if `A` has values in `𝔤^c`.  The second
part is upstream's `retained_background_gauge_chart_on_blocks`, there with a bound of the
derivative of `A` too. -/
theorem exists_principalAdmissibleTransformation_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ S : SeqDom, hS S = h →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ 2 * α ≤ ρ →
      LatticeKappa.IsGField G U →
      (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ μ x, vectorBlockSpacing S x * ‖A μ x‖ ≤ ρ) →
      (∀ p, PrincipalAdmissibleTransformationAnalyticChart S .mean U
        (AverageHolo.moveC U (aC S • A)) p) ∧
      ((∀ μ x, A μ x ∈ G.lieC) → ∀ x, principalAdmissibleTransformation S .mean U
        (AverageHolo.moveC U (aC S • A)) x ∈ G.complexified) := by
  obtain ⟨r, hr, -, hComplex⟩ := pairTransformation_mem_complexified_of_real_chart G hGc
  obtain ⟨c₄, -, c, C₁, C₂, -, -, hc, -, -, -, -, -, hPair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh hr
  refine ⟨c / 4, by positivity, fun S hS U α hα hαc hGF hpl A hA ↦ ?_⟩
  obtain ⟨E, hOpen, hConvex, hZero, hMem⟩ :=
    exists_pair_weighted_open_chart (N := N) S (c / 2) (half_pos hc)
  have hE : ((0 : Form1 N _), A) ∈ E := (hMem _).2 fun μ x ↦
    ⟨by simp [half_pos hc], (hA μ x).trans_lt (by linarith)⟩
  have hAt (q) (hq : q ∈ E) := hPair S hS U q.1 q.2 α hα (hαc.trans (by linarith)) hGF hpl
    fun μ x ↦ ⟨((hMem q).1 hq μ x).1.le, ((hMem q).1 hq μ x).2.le⟩
  refine ⟨fun p ↦ ?_, fun hLie x ↦ ?_⟩
  · have h := ((hAt _ hE).1.open_charts p).principal
    simpa only [smul_zero, AverageHolo.moveC_zero] using h
  · have h := (hAt _ hE).1.principal x
    simp only [smul_zero, AverageHolo.moveC_zero] at h
    rw [h]
    exact hComplex S U E hOpen hConvex hZero x (fun q hq ↦ (hAt q hq).1.holomorphic x)
      (fun q hq ↦ (hAt q hq).2 x) (fun q hq h₀ h₁ ↦ (hAt q hq).1.real h₀ h₁ x) (0, A) hE
      (fun _ _ ↦ G.lie_subset_lieC G.zero_mem_lie) hLie

open MultiscaleAverages LatticePaths LatticeKappa AverageHolo RetainedGaugedBound
  RetainedInteriorParentChain BlockPaths RegularAverages in
/-- **Two small complex moves on one block** (Core, `lem:admissible-explicit`, `lem:gauged-bound`),
on a sequence of domains: for every `r > 0` there are numbers `ρ > 0` and `C > 0`, depending on `r`,
`G` and the block size only, with the following property.  Let `Δ` be the block of a point of the
determining set, of the scale `a_j`, `U` a gauge field with `|U(∂p) - 1| ≤ α (a₀/a_j)²`, `α ≤ ρ`, at
the plaquettes with corners in `Δ`, and `A` and `H` forms with values in `𝔤^c` and with
`a_j |A| ≤ t' ≤ ρ` and `a_j |H| ≤ t ≤ ρ` on the bonds of `Δ`.  Then at the base `V = e^{ia₀A}U` the
averages, the transports and the site factors of the move of `V` by `H` are within `r` of `1` on
`Δ`, and the transformation of `e^{ia₀H}V` relative to `V` is within `C t` of `1` at every point of
`Δ`. -/
theorem exists_move_of_move_chart (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h)
    {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ S : SeqDom, hS S = h → ∀ (p : BPt S)
      (U : Config N (SequenceAverages.N0 S)) (A H : Form1 N (SequenceAverages.N0 S)) (α t' t : ℝ),
      IsGField G U → 0 ≤ α → α ≤ ρ → 0 ≤ t' → t' ≤ ρ → 0 ≤ t → t ≤ ρ →
      (∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Δy p.val) μ ν x →
        hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          α * (a0 S / sp S.L S.k p.val.1) ^ 2) →
      (∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val →
        A μ x ∈ G.lieC ∧ sp S.L S.k p.val.1 * ‖A μ x‖ ≤ t') →
      (∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val →
        sp S.L S.k p.val.1 * ‖H μ x‖ ≤ t) →
      AdmissibleTransformationGroupChart S .mean (moveC U (aC S • A))
          (moveC (moveC U (aC S • A)) (aC S • H)) p r₀ ∧
        ∀ x, S.ef x ∈ S.Δy p.val →
          ‖(principalAdmissibleTransformation S .mean (moveC U (aC S • A))
            (moveC (moveC U (aC S • A)) (aC S • H)) x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * t := by
  classical
  obtain ⟨δOrder, C₂, hδOrder, hC₂, hOrder⟩ := admissiblePair_order_levels G hGc h hh
  obtain ⟨rMean, hrMean, hMean, -⟩ := G_radius G hGc
  set r := min (min rMean (1 / 131072)) r₀ with hr_def
  have hr : 0 < r := by positivity
  have hr₁ : r ≤ 1 / 131072 := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨δChart, hδChart, hGroupChart⟩ := pair_group_chart_of_order_levels G hGc h hr hC₂
  set L : ℝ := ((2 * h + 1 : ℕ) : ℝ) with hL_def
  have hL : 0 ≤ L := by positivity
  set C₁ := 384 * L + 192 * L * (4 * (2 * C₂ + 5)) + 1 with hC₁_def
  have hC₁ : 0 < C₁ := by positivity
  -- one constant which dominates all the smallness conditions
  set K := 12 * (h : ℝ) ^ 2 * Real.sqrt N + 2 ^ 10 * L + C₂ + 56 * C₁ + 768 * L +
    pairSizeConstant 1 C₁ C₂ + 2 ^ 9 * L * (4 * (2 * C₂ + 5)) + 1 with hK_def
  have hP : 0 ≤ 12 * (h : ℝ) ^ 2 * Real.sqrt N := by positivity
  have hCb : 0 ≤ pairSizeConstant 1 C₁ C₂ :=
    (by positivity : 0 ≤ 32 * C₁ + 4 * C₂).trans (le_max_left _ _)
  have hK' : 0 ≤ 2 ^ 9 * L * (4 * (2 * C₂ + 5)) := by positivity
  have hK : 0 < K := by positivity
  refine ⟨min (min δOrder δChart) (r / K), 28 * C₁, by positivity, by positivity, ?_⟩
  intro S hS p U A H α t' t hU hα hαρ ht' ht'ρ ht htρ hPla hA hH
  subst hS
  obtain ⟨⟨hα₁, hα₂⟩, hα₃⟩ := by simpa only [le_min_iff] using hαρ
  obtain ⟨⟨ht₁, ht₂⟩, ht₃⟩ := by simpa only [le_min_iff] using htρ
  obtain ⟨⟨ht₁', ht₂'⟩, ht₃'⟩ := by simpa only [le_min_iff] using ht'ρ
  have hbudget {s E : ℝ} (hs : 0 ≤ s) (hs' : s ≤ r / K) (hE : E ≤ K) : E * s ≤ r :=
    (mul_le_mul_of_nonneg_right hE hs).trans (by rwa [mul_comm, ← le_div_iff₀ hK])
  have hSL : (S.L : ℝ) = L := by rw [hL_def]; exact_mod_cast L_eq S
  have hSize (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k j :=
    RetainedInteriorAveragesStep.level_size S (hj.trans_le p.property.1)
  have hSize' (j : ℕ) (hj : j < p.val.1) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k j :=
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans (hSize j hj)
  -- the fields, extended from the block to its neighbour in the chart
  obtain ⟨c, hc⟩ := exists_determiningChart_centre S p
  have ha₀ : 0 < a0 S := a0_pos S
  have hsp : 0 < sp S.L S.k p.val.1 := Lattices.sp_pos S.Lpos _
  have hratio : a0 S / sp S.L S.k p.val.1 = (L ^ p.val.1)⁻¹ := by
    change a0 S / ((S.L : ℝ) ^ p.val.1 * a0 S) = _
    have : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    rw [← hSL]
    field_simp
  obtain ⟨U', A', hU', hUU', hWW', hA', hP'⟩ := exists_move_chart_extension G S p U (aC S • A) c hU
    hc (β := α * ((L ^ 2)⁻¹) ^ p.val.1) (η := t' * (L ^ p.val.1)⁻¹) (by positivity) (by positivity)
    (fun μ ν z hne hz ↦ (hPla μ ν z hne hz).trans_eq (by
      rw [hratio, ← inv_pow, ← inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]))
    (fun μ z hz hz' ↦ by
      obtain ⟨hLie, hn⟩ := hA μ z hz hz'
      refine ⟨?_, ?_⟩
      · obtain ⟨X, hX, Y, hY, he⟩ := hLie
        refine ⟨aC S • X, G.smul_mem_lie hX (a0 S), aC S • Y, G.smul_mem_lie hY (a0 S), ?_⟩
        change aC S • A μ z = (aC S • X) + Complex.I • (aC S • Y)
        rw [he, smul_add, smul_comm (aC S) Complex.I]
      · change ‖aC S • A μ z‖ ≤ _
        rw [norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg ha₀.le, ← hratio]
        rw [← le_div_iff₀' hsp] at hn
        exact (mul_le_mul_of_nonneg_left hn ha₀.le).trans_eq (by ring))
  set H' : Form1 N (SequenceAverages.N0 S) := fun μ z ↦
    if S.ef z ∈ S.Δy p.val ∧ S.ef (z + unit _ μ) ∈ S.Δy p.val then aC S • H μ z else 0 with hH'_def
  have hH' (μ) (z) : ‖H' μ z‖ ≤ t * (L ^ p.val.1)⁻¹ := by
    rw [hH'_def]
    beta_reduce
    split_ifs with hz
    · have hn := hH μ z hz.1 hz.2
      rw [norm_smul, aC, Complex.norm_real, Real.norm_of_nonneg ha₀.le, ← hratio]
      rw [← le_div_iff₀' hsp] at hn
      exact (mul_le_mul_of_nonneg_left hn ha₀.le).trans_eq (by ring)
    · rw [norm_zero]
      positivity
  have hWW'' : AgreesOnDeterminingBlock S p 0 (moveC (moveC U (aC S • A)) (aC S • H))
      (moveC (moveC U' A') H') := fun μ y hy hy' ↦ by
    refine congrArg₂ (· * ·) (congrArg expU (congrArg _ ?_)) (hWW' μ y hy hy')
    exact (ite_eq_left ⟨hy, hy'⟩).symm
  -- the averages of all the orders and the charts on the block
  have hLevels := hOrder S rfl U' hU' p.val.1 p.property.1 0 c α t' t hSize hα hα₁ ht' ht₁' ht ht₁
    (fun μ ν z _ ↦ hP' μ ν z) A' H' (fun μ z _ ↦ hA' μ _) fun μ z _ ↦ hH' μ _
  obtain ⟨hStep, hR⟩ := pairChainStepData_of_order_levels G hGc S p U' A' H' c (C₁ := C₁) (r := r)
    hU' hα ht' ht hC₂ hc hLevels (fun hV hQ ↦ hMean hV fun i ↦
      (hQ i).trans ((min_le_left _ _).trans (min_le_left _ _)))
    (by
      refine le_trans ?_ (le_min le_rfl hr₁)
      exact (hbudget hα hα₃ (E := 12 * (hS S : ℝ) ^ 2 * Real.sqrt N) (by linarith)).trans' (by
        linarith))
    (by rw [hSL]; linarith [hbudget ht' ht₃' (E := 2 ^ 9 * L * (4 * (2 * C₂ + 5))) (by linarith)])
    (by rw [hSL]; linarith [hbudget ht ht₃ (E := 2 ^ 10 * L) (by linarith)])
    (by linarith [hbudget ht ht₃ (E := C₂) (by linarith)])
    (by rw [hSL]; have : 0 ≤ 192 * L * (4 * (2 * C₂ + 5)) := by positivity
        linarith)
    (by rw [hSL]; linarith)
    (by linarith [hbudget ht ht₃ (E := 56 * C₁) (by linarith), log_two_gt_eighth])
    (by rw [hSL]; linarith [hbudget ht ht₃ (E := 768 * L) (by linarith)])
    (by linarith)
  have hchart := hGroupChart S rfl p U' A' H' c α t' t hU' hα hα₂ ht' ht₂' ht ht₂ hc hLevels hR
  have hchart' := admissiblePair_groupChart_of_agreement S p _ (moveC U (aC S • A)) _
    (moveC (moveC U (aC S • A)) (aC S • H)) (fun μ y hy hy' ↦ (hWW' μ y hy hy').symm)
      (fun μ y hy hy' ↦ (hWW'' μ y hy hy').symm) hchart
  refine ⟨admissiblePair_groupChart_mono S p _ _ (min_le_right _ _) hchart', fun x hx ↦ ?_⟩
  have hsize := (admissible_pair_size_of_chain_data_ge_three S p (moveC U' A')
    (moveC (moveC U' A') H') hC₁.le hC₂ ht' ht (c₄ := 1)
    (by linarith [hbudget ht ht₃ (E := pairSizeConstant 1 C₁ C₂) (by linarith)])
    (by linarith [hbudget ht' ht₃' (E := pairSizeConstant 1 C₁ C₂) (by linarith)]) hStep x hx).1
  rw [principalAdmissibleTransformation_eq_series_on_block S .mean _ _ p hSize' (r := r)
      (by linarith) hchart' x hx,
    admissibleTransformation_congr_on_determining_block S .mean p hSize' hWW' hWW'' x hx]
  exact hsize

open MultiscaleAverages LatticePaths LatticeKappa AverageHolo RetainedGaugedBound
  RetainedInteriorParentChain BlockPaths RegularAverages in
/-- **The transformation of a small complex move on one block** (Core, `lem:gauged-bound`), on a
sequence of domains: there are numbers `ρ > 0` and `C > 0`, depending on `G` and the block size
only, with the following property.  Let `Δ` be the block of a point of the determining set, of the
scale `a_j`, `U` a gauge field with `|U(∂p) - 1| ≤ α (a₀/a_j)²`, `α ≤ ρ`, at the plaquettes with
corners in `Δ`, and `A` a form with values in `𝔤^c` and `a_j |A| ≤ t ≤ ρ` on the bonds of `Δ`.  Then
the transformation of `e^{ia₀A}U` relative to `U` is within `C t` of `1` at every point of `Δ`. The
field `U` need not be in the axial gauge, which the Core assumes: upstream's form of the lemma with
this assumption is `RetainedGaugedBound.retained_gauged_bound`. -/
theorem exists_norm_principalAdmissibleTransformation_sub_one_le (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ S : SeqDom, hS S = h → ∀ (p : BPt S)
      (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) (α t : ℝ),
      IsGField G U → 0 ≤ α → α ≤ ρ → 0 ≤ t → t ≤ ρ →
      (∀ μ ν x, μ ≠ ν → PlaqIn (S.ef ⁻¹' S.Δy p.val) μ ν x →
        hs ((plaq U μ ν x : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
          α * (a0 S / sp S.L S.k p.val.1) ^ 2) →
      (∀ μ x, S.ef x ∈ S.Δy p.val → S.ef (x + unit _ μ) ∈ S.Δy p.val →
        A μ x ∈ G.lieC ∧ sp S.L S.k p.val.1 * ‖A μ x‖ ≤ t) →
      ∀ x, S.ef x ∈ S.Δy p.val →
        ‖(principalAdmissibleTransformation S .mean U (moveC U (aC S • A)) x :
          Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * t := by
  obtain ⟨ρ, C, hρ, hC, H⟩ := exists_move_of_move_chart G hGc h hh one_pos
  refine ⟨ρ, C, hρ, hC, fun S hS p U A α t hU hα hαρ ht htρ hPla hA x hx ↦ ?_⟩
  have key := (H S hS p U 0 A α 0 t hU hα hαρ le_rfl hρ.le ht htρ hPla
    (fun μ x _ _ ↦ ⟨by simpa using G.lie_subset_lieC G.zero_mem_lie, by simp⟩)
      fun μ x h₁ h₂ ↦ (hA μ x h₁ h₂).2).2 x hx
  simpa only [smul_zero, moveC_zero] using key

end CoreLean.RetainedVariational

namespace CoreLean.WilsonLoop.DomainSeq

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators RetainedGauge
  RetainedVariational RetainedAdmissiblePair PairConcrete WalkLocal LatticePaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **The plaquettes on the determining blocks** (Core, `lem:support`): if the plaquettes of `U` in
`W ∩ Ω_j` are at most `α (a₀/a_j)²`, for a set `W` with a collar, then so are the plaquettes of `U`
which the averages on the determining blocks of a positive scale read. -/
theorem determiningBlockPlaquetteChart_of_plaqDev_le [CompactSpace G.carrier] {S : Scales}
    {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
    (hRM : 2 * S.L ≤ R * S.L ^ e) {W : Finset (Site S.size)} (hW : D.HasCollar W)
    {U : GField G S.size} {α : ℝ} (hα : 0 ≤ α)
    (hU : ∀ j ≤ S.k, ∀ q ∈ plaquettesIn (W ∩ D.Ω j),
      (plaqDev U q : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) (p : BPt D.toSeqDom)
    (hp : 1 ≤ p.val.1) :
    DeterminingBlockPlaquetteChart D.toSeqDom p (U.toConfig.cast D.size_eq_N0) α := by
  refine determiningBlock_chart_plaquettes_local D.toSeqDom p hp (by exact_mod_cast hRM) _ hα
    (Site.cast D.size_eq_N0 '' (W : Set (Site S.size))) (fun x hx hd ↦ ?_) fun μ ν x _ hx ↦ ?_
  · -- the points within `2 a_j` of `p` in `Ω_{j-1}` lie in the collar of `W`
    have hW' := supportCollar_iff.2 hW
    rcases hp.eq_or_lt with h1 | h2
    · exact hW' x p.val.2 (h1 ▸ p.property.2.1.1) (h1 ▸ hd)
    · exact hW' x _ (D.toSeqDom.Ω_anti (by omega) hx) (by
        rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos D.toSeqDom.Lpos _).le)
  · obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
    have hmem (z : Site S.size) (hz : z.cast D.size_eq_N0 ∈ Site.cast D.size_eq_N0 ''
        (W : Set (Site S.size)) ∩ D.toSeqDom.ef ⁻¹' D.toSeqDom.Ω (p.val.1 - 1)) :
        z ∈ W ∩ D.Ω (p.val.1 - 1) :=
      mem_inter.2 ⟨Site.cast_mem_image_cast.1 hz.1, by simpa using D.ef_mem_toSeqDom_Ω.1 hz.2⟩
    have h := plaqDev_le_of_forall_mem_plaquettesIn (by positivity)
      (hU _ ((Nat.sub_le _ 1).trans p.property.1)) (x := x) (μ := μ) (ν := ν) (by
        simp only [plaqCorners, insert_subset_iff, singleton_subset_iff]
        obtain ⟨h₀, h₁, h₂, h₃⟩ := hx
        simp only [← Site.cast_add_unit] at h₁ h₂ h₃
        exact ⟨hmem _ h₀, hmem _ h₁, hmem _ h₂, hmem _ h₃⟩)
    rw [← plaqDev_cast_apply_cast D.size_eq_N0] at h
    rw [D.a0_toSeqDom, D.sp_toSeqDom, ← GField.toConfig_cast]
    exact h

omit [NeZero N] in
/-- **The plaquettes of a regular field on the determining blocks** (Core, `lem:support`): if the
restriction of `U` to a set `W` with a collar lies in `𝔘_W(α)`, the plaquettes of `U` which the
averages on the determining blocks of a positive scale read are those of `𝔘(α)`. -/
theorem determiningBlockPlaquetteChart_of_mem_regularFields [CompactSpace G.carrier] {S : Scales}
    {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hG : G.LieInput}
    (hRM : 2 * S.L ≤ R * S.L ^ e) {W : Finset (Site S.size)} (hW : D.HasCollar W)
    {U : GField G S.size} {α : ℝ} (hα : 0 ≤ α)
    (hU : SupportField.restrict W U ∈ regularFields D W hG α) (p : BPt D.toSeqDom)
    (hp : 1 ≤ p.val.1) :
    DeterminingBlockPlaquetteChart D.toSeqDom p (U.toConfig.cast D.size_eq_N0) α :=
  determiningBlockPlaquetteChart_of_plaqDev_le hRM hW hα
    (restrict_mem_regularFields_iff U |>.1 hU).1 p hp

/-- **The gauged move of a field with small plaquettes by a small complex form is defined** (Core,
`lem:admissible-explicit`(iii), which assumes the operations to be defined): there is `ρ > 0`,
depending on `G` and `L` only, such that for a set `W` with a collar, a field `U` whose plaquettes
in `W ∩ Ω_j` are at most `α (a₀/a_j)²`, `α ≤ ρ`, and a form `A` with complex values and
`a_j |A(b)| ≤ ρ` at the sites of the scale `a_j`, the averages, the transports and the logarithms in
the gauge transformation `g` of `𝒢(A; U) = (e^{ia₀A}U)^g` are in their open charts, and `g` has
values in `G^c` if `A` has values in `𝔤^c`. -/
theorem exists_moveGauge_chart_of_plaqDev_le (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ (W : Finset (Site S.size)), D.HasCollar W → ∀ (U : GField G S.size) (α : ℝ), 0 ≤ α →
      α ≤ ρ → (∀ j ≤ S.k, ∀ q ∈ plaquettesIn (W ∩ D.Ω j),
        (plaqDev U q : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) →
      ∀ A : Form1 N S.size,
      (∀ μ x, vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) * ‖A μ x‖ ≤ ρ) →
      (∀ p, PrincipalAdmissibleTransformationAnalyticChart D.toSeqDom .mean
        (U.toConfig.cast D.size_eq_N0) (AverageHolo.moveC (U.toConfig.cast D.size_eq_N0)
          (aC D.toSeqDom • Form1.cast D.size_eq_N0 A)) p) ∧
      ((∀ μ x, A μ x ∈ G.lieC) → ∀ x, D.moveGauge A U.toConfig x ∈ G.complexified) := by
  by_cases hL : 1 ≤ (L - 1) / 2
  · obtain ⟨c, hc, H⟩ :=
      exists_principalAdmissibleTransformation_chart G G.isClosed_mats ((L - 1) / 2) hL
    have hL₀ : (0 : ℝ) < L := by
      have : 0 < L := by omega
      exact_mod_cast this
    refine ⟨min c (c / L ^ 2), by positivity, ?_⟩
    intro S hS e he R _ D hRM W hW U α hα hαρ hU A hA
    have hα' : (S.L : ℝ) ^ 2 * α ≤ c := by
      rw [hS]
      exact (le_div_iff₀' (by positivity)).1 (hαρ.trans (min_le_right _ _))
    have hGF : LatticeKappa.IsGField G (U.toConfig.cast D.size_eq_N0) := by
      rw [← GField.toConfig_cast]
      exact GField.isGField_toConfig _
    obtain ⟨h₁, h₂⟩ := H D.toSeqDom (hS ▸ rfl) _ α hα hα' hGF
      (determiningBlockPlaquetteChart_of_plaqDev_le hRM hW hα hU) (Form1.cast D.size_eq_N0 A)
      fun μ x ↦ by
        obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x
        rw [Form1.cast_apply_cast]
        exact (hA μ x).trans (min_le_left _ _)
    refine ⟨h₁, fun hLie x ↦ h₂ (fun μ y ↦ ?_) _⟩
    obtain ⟨y, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
    rw [Form1.cast_apply_cast]
    exact hLie μ y
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩

/-- **The gauged move of a regular field by a small complex form is defined** (Core,
`lem:admissible-explicit`(iii), which assumes the operations to be defined): there is `ρ > 0`,
depending on `G` and `L` only, such that for a field `U` whose restriction to a set `W` with a
collar lies in `𝔘_W(α)`, `α ≤ ρ`, and a form `A` with complex values and `a_j |A(b)| ≤ ρ` at the
sites of the scale `a_j`, the averages, the transports and the logarithms in the gauge
transformation `g` of `𝒢(A; U) = (e^{ia₀A}U)^g` are in their open charts, and `g` has values in
`G^c` if `A` has values in `𝔤^c`. -/
theorem exists_moveGauge_chart [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ (W : Finset (Site S.size)), D.HasCollar W → ∀ (U : GField G S.size) (α : ℝ), 0 ≤ α →
      α ≤ ρ → SupportField.restrict W U ∈ regularFields D W hG α →
      ∀ A : Form1 N S.size,
      (∀ μ x, vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) * ‖A μ x‖ ≤ ρ) →
      (∀ p, PrincipalAdmissibleTransformationAnalyticChart D.toSeqDom .mean
        (U.toConfig.cast D.size_eq_N0) (AverageHolo.moveC (U.toConfig.cast D.size_eq_N0)
          (aC D.toSeqDom • Form1.cast D.size_eq_N0 A)) p) ∧
      ((∀ μ x, A μ x ∈ G.lieC) → ∀ x, D.moveGauge A U.toConfig x ∈ G.complexified) := by
  obtain ⟨ρ, hρ, H⟩ := exists_moveGauge_chart_of_plaqDev_le G L
  exact ⟨ρ, hρ, fun hS _ _ _ _ D hRM W hW U α hα hαρ hU ↦
    H hS D hRM W hW U α hα hαρ (restrict_mem_regularFields_iff U |>.1 hU).1⟩

/-- **The gauge transformation of a real gauged move has values in `G`** (Core, `def:gauged-move`,
`lem:gauged-bound`): there is `ρ > 0`, depending on `G` and `L` only, such that for a set `W`
with a collar, a gauge field `U` whose plaquettes in `W ∩ Ω_i` are at most `α (a₀/a_i)²`, `α ≤ ρ`,
and a form `A` with values in `𝔤` and `a_j |A(b)| ≤ ρ` at the sites of the scale `a_j`, the gauge
transformation `g` of `𝒢(A; U) = (e^{ia₀A}U)^g` has values in `G`.

It is the clause of `exists_moveGauge_chart_of_plaqDev_le` on the values, for real forms. -/
theorem exists_moveGauge_mem (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e →
      ∀ {W : Finset (Site S.size)}, D.HasCollar W → ∀ {U : GField G S.size} {α : ℝ}, 0 ≤ α →
      α ≤ ρ → (∀ i ≤ S.k, ∀ q ∈ plaquettesIn (W ∩ D.Ω i),
        (plaqDev U q : ℝ) ≤ α * (S.spacing 0 / S.spacing i) ^ 2) →
      ∀ {A : Form1 N S.size}, (∀ μ x, A μ x ∈ G.lie) →
      (∀ μ x, vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) * ‖A μ x‖ ≤ ρ) →
      ∀ x, D.moveGauge A U.toConfig x ∈ G.carrier := by
  by_cases hL : 1 ≤ (L - 1) / 2
  swap
  · exact ⟨1, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩
  obtain ⟨ρ, hρ, H⟩ := principal_gauge_analytic G G.isClosed_mats ((L - 1) / 2) hL
  have hL₀ : (0 : ℝ) < L := by
    have : 0 < L := by omega
    exact_mod_cast this
  refine ⟨min (ρ / 2) (2 * ρ / L ^ 2), by positivity, ?_⟩
  intro S hS e he R _ D hRM W hW U α hα hαρ hU A hA hAn x
  have hα' : (S.L : ℝ) ^ 2 * α ≤ 2 * ρ := by
    rw [hS]
    exact (le_div_iff₀' (by positivity)).1 (hαρ.trans (min_le_right _ _))
  refine (H D.toSeqDom (hS ▸ rfl) (U.toConfig.cast D.size_eq_N0) α hα hα' ?_
    (determiningBlockPlaquetteChart_of_plaqDev_le hRM hW hα hU)
    (determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)) (Form1.cast D.size_eq_N0 A)
    (fun i y hy _ ↦ ?_) (x.cast D.size_eq_N0)
    (mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0))).2 fun i y ↦ ?_
  · rw [← GField.toConfig_cast]
    exact GField.isGField_toConfig _
  · rw [← determiningBlock_local_spacing _ _ y hy]
    obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
    rw [Form1.cast_apply_cast]
    exact (hAn i z).trans (min_le_left _ _)
  · obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 y
    rw [Form1.cast_apply_cast]
    exact hA i z

/-- **The gauge transformation of a real move of the trivial field takes its values in `G`** (Core,
`lem:admissible-explicit`, `eq:gauged-move`): there is a number `ρ > 0`, depending on `G` and `L`
only, such that this holds for the forms `A` with values in `𝔤` with `a(x)|A(x)| ≤ ρ`, `a(x)` the
spacing of the block of `x`.  It is `exists_moveGauge_mem` at the base `1`. -/
theorem exists_moveGauge_one_mem [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
      ∀ (A : Form1 N S.size), (∀ μ x, A μ x ∈ G.lie) →
      (∀ μ x, vectorBlockSpacing D.toSeqDom (x.cast D.size_eq_N0) * ‖A μ x‖ ≤ ρ) →
      ∀ x, D.moveGauge A 1 x ∈ G.carrier := by
  obtain ⟨ρ, hρ, H⟩ := exists_moveGauge_mem G L
  refine ⟨ρ, hρ, fun {S} hS {e he R _} D hRM A hA hAn x ↦ ?_⟩
  rw [← GField.toConfig_one (G := G)]
  exact H hS hRM D.hasCollar_univ (U := 1) le_rfl hρ.le
    ((restrict_mem_regularFields_iff (1 : GField G S.size)).1
      (one_mem_regularFields (hG := hG) le_rfl)).1 hA hAn x

omit [NeZero N] in
/-- **The plaquettes in a block of a layer** (Core, `def:support`): if the plaquettes of `U` in
`W ∩ Ω_j` are at most `α (a₀/a_j)²`, for a set `W` with a collar, then so are those in a block of
the scale `a_j` with a point of the layer `j`. -/
theorem HasCollar.plaqDev_le [CompactSpace G.carrier] {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    (hW : D.HasCollar W) {U : GField G S.size} {α : ℝ} {j : ℕ} (hj : j ≤ S.k)
    (hU : ∀ q ∈ plaquettesIn (W ∩ D.Ω j),
      (plaqDev U q : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2)
    {y : (S.cells j hj).Idx} {x : Site S.size} (hx : x ∈ (S.cells j hj).sites y)
    (hxj : D.toDomSeq.sc x = j) :
    ∀ q ∈ plaquettesIn ((S.cells j hj).sites y),
      (plaqDev U q : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2 := by
  rintro q hq
  obtain ⟨hlt, hq⟩ := mem_plaquettesIn.1 hq
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · -- a block of the scale `a₀` is a point
    have key (z) (hz : z ∈ (S.cells 0 hj).sites y) : z = (S.cells 0 hj).centre y := by
      rw [← CubeGrid.mem_sites.1 hz, S.centre_cubeOf_zero]
    have h₁ := key _ (hq (mem_plaqCorners_self q.1 q.2.1 q.2.2))
    have h₂ := key (q.1 + unit _ q.2.1) (hq (by simp [plaqCorners]))
    have h₃ : unit S.size q.2.1 = 0 := add_eq_left.1 (h₂.trans h₁.symm)
    have h₄ : (1 : ZMod S.size) = 0 := by simpa [unit] using congrFun h₃ q.2.1
    have h₅ : (2 : ℕ) ∣ 1 := (Dvd.intro _ rfl : 2 ∣ S.size).trans
      ((ZMod.natCast_eq_zero_iff 1 _).1 (by exact_mod_cast h₄))
    omega
  · have hΩ : (S.cells j hj).sites y ⊆ D.Ω j := by
      have := D.isUnion_cells hj x (hxj ▸ D.toDomSeq.mem_sc x)
      rwa [CubeGrid.mem_sites.1 hx] at this
    exact hU q (mem_plaquettesIn.2 ⟨hlt,
      hq.trans (subset_inter ((hΩ.trans (D.Ω_anti hj0)).trans hW.Ω_one_subset) hΩ)⟩)

omit [NeZero N] in
/-- **The plaquettes of a regular field in a block of a layer** (Core, `def:regular-fields`(i),
`def:support`): if the restriction of `U` to a set `W` with a collar lies in `𝔘_W(α)`, the
plaquettes of `U` in a block of the scale `a_j` with a point of the layer `j` are at most `α
(a₀/a_j)²`. -/
theorem HasCollar.plaqDev_le_of_mem_regularFields [CompactSpace G.carrier] {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {hG : G.LieInput}
    {W : Finset (Site S.size)} (hW : D.HasCollar W) {U : GField G S.size} {α : ℝ}
    (hU : SupportField.restrict W U ∈ regularFields D W hG α) {j : ℕ} (hj : j ≤ S.k)
    {y : (S.cells j hj).Idx} {x : Site S.size} (hx : x ∈ (S.cells j hj).sites y)
    (hxj : D.toDomSeq.sc x = j) :
    ∀ q ∈ plaquettesIn ((S.cells j hj).sites y),
      (plaqDev U q : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2 :=
  hW.plaqDev_le hj ((restrict_mem_regularFields_iff U |>.1 hU).1 j hj) hx hxj

omit [NeZero N] in
/-- The bonds of the block of a point of the determining set, on upstream's lattice: a property of
the values of a form on the bonds of the cell of the point holds for the form carried over. -/
theorem forall_cast_of_forall_mem_bondsIn {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    {D : DomainSeq S e he R} {p : BPt D.toSeqDom} {A : Form1 N S.size}
    {P : Matrix (Fin N) (Fin N) ℂ → Prop}
    (hA : ∀ b ∈ bondsIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p)), P (A b.1 b.2)) (μ : Fin 4)
    (z : Site (SequenceAverages.N0 D.toSeqDom)) (hz : D.toSeqDom.ef z ∈ D.toSeqDom.Δy p.val)
    (hz' : D.toSeqDom.ef (z + unit _ μ) ∈ D.toSeqDom.Δy p.val) :
    P (Form1.cast D.size_eq_N0 A μ z) := by
  obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 z
  rw [← Site.cast_add_unit] at hz'
  rw [Form1.cast_apply_cast]
  exact hA (μ, z) (mem_bondsIn.2 ⟨(D.ef_mem_Δy_iff p).1 hz, (D.ef_mem_Δy_iff p).1 hz'⟩)

omit [NeZero N] in
/-- The plaquettes of the block of a point of the determining set, on upstream's lattice. -/
theorem hs_plaq_cast_le_of_forall_mem_plaquettesIn {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq S e he R} {p : BPt D.toSeqDom} {U : GField G S.size} {α : ℝ}
    (hα : 0 ≤ α) (hU : ∀ q ∈ plaquettesIn ((S.cells p.val.1 p.2.1).sites (D.bptSite p)),
      (plaqDev U q : ℝ) ≤ α * (S.spacing 0 / S.spacing p.val.1) ^ 2) (μ ν : Fin 4)
    (z : Site (SequenceAverages.N0 D.toSeqDom))
    (hz : PlaqIn (D.toSeqDom.ef ⁻¹' D.toSeqDom.Δy p.val) μ ν z) :
    hs ((plaq (U.toConfig.cast D.size_eq_N0) μ ν z : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
      α * (a0 D.toSeqDom / sp D.toSeqDom.L D.toSeqDom.k p.val.1) ^ 2 := by
  obtain ⟨z, rfl⟩ := Site.cast_surjective D.size_eq_N0 z
  have hq : plaqCorners z μ ν ⊆ (S.cells p.val.1 p.2.1).sites (D.bptSite p) := by
    obtain ⟨h₀, h₁, h₂, h₃⟩ := hz
    simp only [← Site.cast_add_unit] at h₁ h₂ h₃
    simp only [plaqCorners, insert_subset_iff, singleton_subset_iff]
    exact ⟨(D.ef_mem_Δy_iff p).1 h₀, (D.ef_mem_Δy_iff p).1 h₁, (D.ef_mem_Δy_iff p).1 h₂,
      (D.ef_mem_Δy_iff p).1 h₃⟩
  have h := plaqDev_le_of_forall_mem_plaquettesIn (by positivity) hU hq
  rw [← plaqDev_cast_apply_cast D.size_eq_N0] at h
  rw [D.a0_toSeqDom, D.sp_toSeqDom, ← GField.toConfig_cast]
  exact h

/-- **`lem:gauged-bound`** (Core): there are numbers `ρ > 0` and `C > 0`, depending on `G` and `L`
only, with the following property. Let `Δ` be a block of the scale `a_j` of a sequence of domains
and `x` a point of `Δ` in the layer `j`, so that `Δ = Δ(y)` with `y ∈ Γ_j`. Let `U` be a gauge field
with `|U(∂p) - 1| ≤ α (a₀/a_j)²`, `α ≤ ρ`, for the plaquettes `p` with corners in `Δ`, and `A` a
form with values in `𝔤^c` and `a_j |A| ≤ t ≤ ρ` on the bonds of `Δ`. Then the gauge transformation
`g` of `𝒢(A; U) = (e^{ia₀A}U)^g` satisfies `‖g(x) - 1‖ ≤ C t`. The Core assumes also that `U` is in
the axial gauge on `Δ`, which is not needed. -/
theorem exists_norm_moveGauge_sub_one_le (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] (D : DomainSeq S e he R) (U : GField G S.size) (A : Form1 N S.size) (α t : ℝ),
      0 ≤ α → α ≤ ρ → 0 ≤ t → t ≤ ρ →
      ∀ (j : ℕ) (hj : j ≤ S.k) (y : (S.cells j hj).Idx),
      ∀ x ∈ (S.cells j hj).sites y, D.toDomSeq.sc x = j →
      (∀ q ∈ plaquettesIn ((S.cells j hj).sites y),
        (plaqDev U q : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ b ∈ bondsIn ((S.cells j hj).sites y),
        A b.1 b.2 ∈ G.lieC ∧ S.spacing j * ‖A b.1 b.2‖ ≤ t) →
      ‖(D.moveGauge A U.toConfig x : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ C * t := by
  by_cases hL : 1 ≤ (L - 1) / 2
  · obtain ⟨ρ, C, hρ, hC, H⟩ := exists_norm_principalAdmissibleTransformation_sub_one_le G
      G.isClosed_mats ((L - 1) / 2) hL
    refine ⟨ρ, C, hρ, hC, ?_⟩
    intro S hS e he R _ D U A α t hα hαρ ht htρ j hj y x hx hxj hP hA
    subst hS
    set p := determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0) with hp_def
    have hxp := mem_determiningBlockOfFine D.toSeqDom (x.cast D.size_eq_N0)
    obtain ⟨hs, hxp'⟩ := D.sc_eq_and_mem_sites_of_ef_mem_Δy p hxp
    obtain rfl : p.val.1 = j := hs.symm.trans hxj
    obtain rfl : D.bptSite p = y := (CubeGrid.mem_sites.1 hxp').symm.trans (CubeGrid.mem_sites.1 hx)
    refine H D.toSeqDom rfl p (U.toConfig.cast D.size_eq_N0) (Form1.cast D.size_eq_N0 A) α t ?_
      hα hαρ ht htρ (fun μ ν z _ ↦ hs_plaq_cast_le_of_forall_mem_plaquettesIn hα hP μ ν z)
        (D.sp_toSeqDom p.val.1 ▸ forall_cast_of_forall_mem_bondsIn
          (P := fun X ↦ X ∈ G.lieC ∧ S.spacing p.val.1 * ‖X‖ ≤ t) hA) (x.cast D.size_eq_N0) hxp
    rw [← GField.toConfig_cast]
    exact GField.isGField_toConfig _
  · exact ⟨1, 1, one_pos, one_pos, fun {S} hS ↦ absurd S.three_le_L (by omega)⟩

end CoreLean.WilsonLoop.DomainSeq
