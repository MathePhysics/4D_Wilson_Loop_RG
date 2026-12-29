module

public import CoreLean.WilsonLoop.Core.ComplexStageData
public import CoreLean.WilsonLoop.Core.LabelDataComplexLast
public import CoreLean.WilsonLoop.Core.UnitMapsAnalytic

/-!
# The linearising move near a reference field — `lem:label-data-complex`, `prop:unit-linearising`

The data `eq:label-data` of a stage of the label are `e^{iB(B)}V`, with the field
`B(B) = CB - hD̃(CB)` of the coordinates `B` formed at the reference field `V` on the unit lattice
(`linearisedMove`).  The step in the proof of `lem:label-data-complex` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) compares it at two reference fields: a gauge field `V₀`
and a complex move `V = e^{iY}V₀` of it, and at two coordinates `B₀` and `B` with values in `𝔤^c`.
This file has that comparison on the unit lattice.

At a reference field `V₀` which has the property of `def:coordinate-setting`(iii) with a radius
strictly inside the allowed one, so has every small complex move, with the same transformations
`u_c` (the second part of `prop:unit-linearising`(iv)); the field `B(B)` is holomorphic in `V` and
`B`, bounded by `a_7`, and has its values in `𝔤^c`.  Along the segment from `(V₀, B₀)` to `(V, B)`
the lemma of Schwarz gives the bound of the difference.

## Main statements

* `CoreLean.WilsonLoop.IsNearTrivialWith.exists_of_isMoveOn`: `prop:unit-linearising`(iv), the
  second part.
* `CoreLean.WilsonLoop.IsCoordinateSetting.of_near`: the property at the bonds of `𝖼'` alone is a
  setting of the coordinates, with all bonds in `𝖻'`.
* `CoreLean.WilsonLoop.analyticAt_unitLinearising_comp`: `B ↦ B - hD̃(B)` is analytic jointly in the
  configuration and in `B`.
* `CoreLean.WilsonLoop.exists_isMoveOn_linearisedMove`: the comparison.

## References

* Core, `lem:label-data-complex` (its proof), `eq:label-data`, `prop:unit-linearising`(i), (ii),
  (iv), `lem:unit-average-bond`, `def:coordinate-setting`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {r : ℝ} {L m : ℕ} [NeZero (L * m)]

/-! ### The setting at a move of the reference field -/

/-- **The property of `def:coordinate-setting`(iii) at a small complex move** (Core,
`prop:unit-linearising`(iv), the second part): if `V^u = e^{iA}` on the bonds of the blocks of `c`
with `A` in `𝔤^c`, `‖A‖ ≤ ρ`, and `W = e^{iB}V` there with `B` in `𝔤^c`, `‖B‖ ≤ δ`, then
`W^u = e^{iA'}` with `A'` in `𝔤^c`, `‖A'‖ ≤ (3/2)(δ + ρ)`, for `δ + ρ < 1/10`. -/
theorem IsNearTrivialWith.exists_of_isMoveOn (hG : G.LieInput) {V W : Config N (L * m)}
    {c : Fin 4 × Site m} {ρ δ : ℝ} {u : Site (L * m) → GLN} {A : Form1 N (L * m)}
    (h : IsNearTrivialWith L G V c ρ u A) (hA : Form1.ValuedIn (blockPair L c.1 c.2) G.lieC A)
    {T : Finset (Fin 4 × Site (L * m))} (hT : ∀ b ∈ Form1.bondsIn (blockPair L c.1 c.2), b ∈ T)
    (hW : G.IsMoveOn T V δ W) (hδ : 0 ≤ δ) (hδρ : δ + ρ < 1 / 10) :
    ∃ A', IsNearTrivialWith L G W c (3 / 2 * (δ + ρ)) u A' ∧
      Form1.ValuedIn (blockPair L c.1 c.2) G.lieC A' := by
  classical
  obtain ⟨B, hB, hWB⟩ := hW.exists_form hG hδ
  set B' : Form1 N (L * m) := fun μ x ↦ if hb : (μ, x) ∈ T then (B ⟨_, hb⟩ : Mat) else 0 with hB'
  have hBn (μ x) : ‖B' μ x‖ ≤ δ := by
    simp only [hB']
    split_ifs with hb
    exacts [(norm_le_pi_norm B _).trans hB, norm_zero.trans_le hδ]
  have hBm (μ x) : B' μ x ∈ G.lieC := by
    simp only [hB']
    split_ifs with hb
    exacts [(B ⟨_, hb⟩).2, (G.lieCSubmodule hG).zero_mem]
  have hBc : blockNorm L c B' ≤ δ := (blockNorm_le_norm c B').trans
    ((pi_norm_le_iff_of_nonneg hδ).2 fun μ ↦ (pi_norm_le_iff_of_nonneg hδ).2 fun x ↦ hBn μ x)
  have key := (h.move (B := B') (by linarith)).mono
    (mul_le_mul_of_nonneg_left (add_le_add_left hBc ρ) (by norm_num : (0 : ℝ) ≤ 3 / 2))
  refine ⟨_, key.congr_config fun σ w hw hw' ↦ ?_,
    fun σ w hw hw' ↦ psi_mem hG ?_ (hA σ w hw hw') ?_⟩
  · have hb : (σ, w) ∈ T := hT _ ⟨hw, hw'⟩
    rw [moveC, hB']
    simp only [hb, ↓reduceDIte]
    exact hWB ⟨_, hb⟩
  · exact GaugeGroup.Ad_mem_lieC_of_mem (h.mem w hw) (hBm σ w)
  · have h₁ : ‖RelativeAverage.AdF u B' σ w‖ = ‖B' σ w‖ :=
      RelativeAverage.norm_AdL_apply (G.unitary _ (h.mem w hw)) (B' σ w)
    have h₂ := (Form1.norm_apply_le_supNormOn A (P := blockPair L c.1 c.2) (b := (σ, w))
      ⟨hw, hw'⟩).trans h.blockNorm_le
    rw [h₁]
    exact (add_le_add (hBn σ w) h₂).trans_lt hδρ

/-- **The property of `def:coordinate-setting`(iii) at the bonds of a set `𝖼'` is a setting of the
coordinates** whose set `𝖻'` consists of all the bonds, so that there is no fixed field.  The
estimates of `prop:unit-linearising`, which do not involve `𝖻'`, thus hold at a configuration with
values in `GL_N(ℂ)`. -/
theorem IsCoordinateSetting.of_near {cs : Finset (Fin 4 × Site m)} {V : Config N (L * m)}
    (h : ∀ c ∈ cs, ∃ u A, IsNearTrivialWith L G V c (unitNearRadius r L) u A) :
    IsCoordinateSetting G r ⟨cs, Finset.univ, fun _ _ ↦ Finset.mem_univ _⟩ V V where
  fixed_mem _ hb := absurd (Finset.mem_univ _) hb.1
  eq_fixed _ _ := rfl
  near := h

/-! ### The values in `𝔤^c` -/

section LieC

variable [NeZero m] {cs : Finset (Fin 4 × Site m)} {V : Config N (L * m)}
  (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
  (h : ∀ c ∈ cs, ∃ u A, IsNearTrivialWith L G V c (unitNearRadius r L) u A ∧
    Form1.ValuedIn (blockPair L c.1 c.2) G.lieC A)
include hG hr hL hm h

omit [NeZero m] in
/-- `h` maps the functions with values in `𝔤^c` on `𝖼'` to forms with values in `𝔤^c` (Core,
`prop:unit-linearising`(i)). -/
theorem unitH_apply_mem_lieC {μ : Form1 N m} (hμ : ∀ c ∈ cs, μ c.1 c.2 ∈ G.lieC) (σ : Fin 4)
    (w : Site (L * m)) : unitH r L V cs μ σ w ∈ G.lieC := by
  rw [unitH_apply, Finset.sum_apply, Finset.sum_apply]
  refine (lieCSubmodule hG).sum_mem fun c hc ↦ ?_
  obtain ⟨u, A, hn, hA⟩ := h c hc
  rw [Form1.single_apply]
  split_ifs
  exacts [inverse_unitQc_mapsTo_lieC hG hr hL hm hn hA (hμ c hc), (lieCSubmodule hG).zero_mem]

omit [NeZero m] in
/-- `C` maps the forms with values in `𝔤^c` to forms with values in `𝔤^c` (Core,
`prop:unit-linearising`(i)). -/
theorem unitProj_apply_mem_lieC {B : Form1 N (L * m)} (hB : ∀ σ w, B σ w ∈ G.lieC) (σ : Fin 4)
    (w : Site (L * m)) : unitProj r L V cs B σ w ∈ G.lieC := by
  rw [unitProj_apply]
  refine (lieCSubmodule hG).sub_mem (hB σ w)
    (unitH_apply_mem_lieC hG hr hL hm h (fun c hc ↦ ?_) σ w)
  obtain ⟨u, A, hn, hA⟩ := h c hc
  exact (lieCSubmodule hG).smul_mem _ (hn.unitQ_apply_mem_lieC hG hr hL hm
    (unitNearRadius_lt_unitRadius_div_four hr.pos hL.pos) hA fun σ w _ _ ↦ hB σ w)

omit [NeZero m] in
/-- `B ↦ B - hD̃(B)` maps the forms with values in `𝔤^c`, of the norm at most `a_7`, to forms with
values in `𝔤^c` (Core, `prop:unit-linearising`(ii)). -/
theorem unitLinearising_apply_mem_lieC {B : Form1 N (L * m)} (hB : ∀ σ w, B σ w ∈ G.lieC)
    (hBn : ‖B‖ ≤ unitFixedRadius r L) (σ : Fin 4) (w : Site (L * m)) :
    unitLinearising r L V cs B σ w ∈ G.lieC := by
  refine (lieCSubmodule hG).sub_mem (hB σ w)
    (unitH_apply_mem_lieC hG hr hL hm h (fun c hc ↦ ?_) σ w)
  obtain ⟨u, A, hn, hA⟩ := h c hc
  exact unitD_apply_mem_lieC hG hr hL hm hn hA (fun σ w _ _ ↦ hB σ w)
    ((blockNorm_le_norm c B).trans hBn)

end LieC

/-! ### Holomorphy -/

/-- **`B ↦ B - hD̃(B)` is analytic jointly in the configuration and the form** (Core,
`prop:unit-linearising`(ii), `lem:unit-average-bond`(iii)): along families `V(p)`, `B(p)` analytic
at `p₀`, such that near `p₀` the property of `def:coordinate-setting`(iii) holds at the bonds of
`𝖼'` and `‖B(p)‖ ≤ a_7`. -/
theorem analyticAt_unitLinearising_comp [NeZero m] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    {cs : Finset (Fin 4 × Site m)} {V : E → Config N (L * m)} {B : E → Form1 N (L * m)} {p₀ : E}
    (hV : ∀ σ w, AnalyticAt ℂ (fun p ↦ (V p σ w : Mat)) p₀) (hB : AnalyticAt ℂ B p₀)
    (hN : ∀ c ∈ cs, ∀ᶠ p in 𝓝 p₀, ∃ u A, IsNearTrivialWith L G (V p) c (unitNearRadius r L) u A)
    (hBn : ∀ᶠ p in 𝓝 p₀, ‖B p‖ ≤ unitFixedRadius r L) :
    AnalyticAt ℂ (fun p ↦ unitLinearising r L (V p) cs (B p)) p₀ := by
  have hloops (c) (hc : c ∈ cs) : (V p₀).AvgLoopsLtAt r L c.1 c.2 := by
    obtain ⟨u, A, h⟩ := (hN c hc).self_of_nhds
    exact h.avgLoopsLtAt hr hL hm (unitNearRadius_le_unitRadius hr.pos hL.pos)
  have hq (c) (hc : c ∈ cs) : IsUnit ((L : ℂ) • unitQc r L (V p₀) c) := by
    obtain ⟨u, A, h⟩ := (hN c hc).self_of_nhds
    exact isUnit_unitQc hr hL hm h unitNearRadius_le_two_mul
  exact hB.sub (analyticAt_unitH_comp_of_apply hL hr.lt_one.le hV hloops hq fun c hc ↦
    analyticAt_unitD_apply_comp hr hL hm hV hB (hN c hc)
      (hBn.mono fun p hp ↦ (blockNorm_le_norm c _).trans hp))

/-! ### The comparison -/

/-- **The linearising move at a move of its reference field** (Core, the step in the proof of
`lem:label-data-complex`): there are `c > 0` and `K ≥ 1`, depending on `G`, `r` and `L` only, with
the following property.  Let `V₀` have the property of `def:coordinate-setting`(iii) at the bonds of
`𝖼'` with half of the radius allowed there, and let `V = e^{iY}V₀` on a set `T` of bonds which
contains those of the blocks of `𝖼'`, `Y` in `𝔤^c`, `‖Y‖_∞ ≤ ε ≤ c`.  Let `B₀` and `B` have values
in `𝔤^c`, `‖B₀‖_∞ ≤ c` and `‖B - B₀‖_∞ ≤ ε`.  Then `V` has the property with a radius strictly
inside the allowed one, `‖CB‖_∞ < a_7` at `V`, and on `T` the move `e^{i[CB - hD̃(CB)]}V` is a move
of `e^{i[C₀B₀ - h₀D̃₀(C₀B₀)]}V₀` by at most `Kε`. -/
theorem exists_isMoveOn_linearisedMove [CompactSpace G.carrier] (hG : G.LieInput)
    (hr : G.IsLogRadius r) {L : ℕ} (hL : Odd L) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {m : ℕ} [NeZero (L * m)], 3 ≤ m →
      ∀ {cs : Finset (Fin 4 × Site m)} {T : Finset (Fin 4 × Site (L * m))}
        {V₀ V : Config N (L * m)} {B₀ B : Form1 N (L * m)} {ε : ℝ}, 0 < ε → ε ≤ c →
      (∀ c ∈ cs, ∃ u A, IsNearTrivialWith L G V₀ c (unitNearRadius r L / 2) u A ∧
        Form1.ValuedIn (blockPair L c.1 c.2) G.lieC A) →
      (∀ c ∈ cs, ∀ b ∈ Form1.bondsIn (blockPair L c.1 c.2), b ∈ T) → G.IsMoveOn T V₀ ε V →
      (∀ σ w, B₀ σ w ∈ G.lieC) → (∀ σ w, B σ w ∈ G.lieC) → ‖B₀‖ ≤ c → ‖B - B₀‖ ≤ ε →
      (∀ c ∈ cs, ∃ ρ < unitNearRadius r L, ∃ u A, IsNearTrivialWith L G V c ρ u A) ∧
        ‖unitProj r L V cs B‖ < unitFixedRadius r L ∧
        G.IsMoveOn T (linearisedMove r L cs V₀ B₀) (K * ε) (linearisedMove r L cs V B) := by
  obtain ⟨c₀, hc₀, hprod⟩ := G.exists_isMoveOn_expU_mul
  have hL0 := hL.pos
  have hρ : 0 < unitNearRadius r L := (by
    have := unitFixedRadius_pos hr.pos hL0
    linarith [three_mul_unitFixedRadius_le_unitNearRadius (r := r) hL0])
  have ha₇ := unitFixedRadius_pos hr.pos hL0
  have hC := unitConst_pos hr.pos hL0
  have hρ₁ : unitNearRadius r L ≤ 1 / 64 := (unitNearRadius_le_div_64 hr.pos hL0).trans
    (by linarith [hr.lt_one])
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = 1 + 2 * L ^ 3 * unitConst r L := ⟨_, rfl⟩
  have hM : 1 ≤ M := by rw [hMdef]; exact le_add_of_nonneg_right (by positivity)
  set a := unitFixedRadius r L
  -- the radius of the disc
  obtain ⟨R, hR, hRρ, hRa⟩ : ∃ R > (0 : ℝ), R ≤ unitNearRadius r L / 8 ∧ M * (2 * R) ≤ a / 4 :=
    ⟨min (unitNearRadius r L / 8) (a / (8 * M)), by positivity, min_le_left _ _, by
      have h := (le_div_iff₀ (by positivity)).1
        (min_le_right (unitNearRadius r L / 8) (a / (8 * M)))
      linarith⟩
  have hK : 0 < 1 + 2 * a / R := by positivity
  refine ⟨min R (min (c₀ / (1 + 2 * a / R)) (c₀ / (4 * M))), 16 * (1 + 2 * a / R), by positivity,
    by have : 0 ≤ 2 * a / R := by positivity
       linarith, ?_⟩
  intro m _ hm cs T V₀ V B₀ B ε hε hεc hnear hT hV hB₀ hB hB₀c hBB
  have : NeZero m := ⟨by omega⟩
  simp only [le_min_iff] at hεc hB₀c
  obtain ⟨hεR, hεK, -⟩ := hεc
  obtain ⟨hB₀R, -, hB₀M⟩ := hB₀c
  rw [le_div_iff₀ hK] at hεK
  rw [le_div_iff₀ (by positivity)] at hB₀M
  -- the path from `(V₀, B₀)` to `(V, B)`
  obtain ⟨p, hp₀, hp₁, hp, hpa⟩ := hV.exists_path hG hε.le
  set q : ℂ → Form1 N (L * m) := fun t ↦ B₀ + t • (B - B₀) with hq
  have hball {t : ℂ} (ht : ‖t‖ ≤ R / ε) : ‖t‖ * ε ≤ R := (le_div_iff₀ hε).1 ht
  have hqn {t : ℂ} (ht : ‖t‖ ≤ R / ε) : ‖q t‖ ≤ 2 * R := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul]
    have := (mul_le_mul_of_nonneg_left hBB (norm_nonneg t)).trans (hball ht)
    linarith
  have hqm (t : ℂ) (σ w) : q t σ w ∈ G.lieC := (lieCSubmodule hG).add_mem (hB₀ σ w)
    ((lieCSubmodule hG).smul_mem _ ((lieCSubmodule hG).sub_mem (hB σ w) (hB₀ σ w)))
  have hrad : 3 / 2 * (R + unitNearRadius r L / 2) < unitNearRadius r L := by linarith
  have hsmall : R + unitNearRadius r L / 2 < 1 / 10 := by linarith
  have hN {δ : ℝ} (hδ : 0 ≤ δ) (hδR : δ ≤ R) {W : Config N (L * m)} (hW : G.IsMoveOn T V₀ δ W)
      (c) (hc : c ∈ cs) : ∃ u A, IsNearTrivialWith L G W c
        (3 / 2 * (R + unitNearRadius r L / 2)) u A ∧
          Form1.ValuedIn (blockPair L c.1 c.2) G.lieC A := by
    obtain ⟨u, A, h, hA⟩ := hnear c hc
    exact ⟨u, h.exists_of_isMoveOn hG hA (hT c hc) (hW.mono subset_rfl hδR) hR.le hsmall⟩
  have hN' {t : ℂ} (ht : ‖t‖ ≤ R / ε) (c) (hc : c ∈ cs) : ∃ u A,
      IsNearTrivialWith L G (p t) c (unitNearRadius r L) u A ∧
        Form1.ValuedIn (blockPair L c.1 c.2) G.lieC A := by
    obtain ⟨u, A, h, hA⟩ := hN (by positivity) (hball ht) (hp t) c hc
    exact ⟨u, A, h.mono hrad.le, hA⟩
  have hset {t : ℂ} (ht : ‖t‖ ≤ R / ε) :=
    IsCoordinateSetting.of_near fun c hc ↦
      let ⟨u, A, h, _⟩ := hN' ht c hc
      (⟨u, A, h⟩ : ∃ u A, IsNearTrivialWith L G (p t) c (unitNearRadius r L) u A)
  have hproj {t : ℂ} (ht : ‖t‖ ≤ R / ε) : ‖unitProj r L (p t) cs (q t)‖ ≤ a / 4 := by
    refine ((hset ht).norm_unitProj_le hr hL (by omega) (q t)).trans ?_
    rw [← hMdef]
    exact (mul_le_mul_of_nonneg_left (hqn ht) (by linarith)).trans hRa
  -- the field of the move along the path
  set f : ℂ → Form1 N (L * m) := fun t ↦
    unitLinearising r L (p t) cs (unitProj r L (p t) cs (q t)) with hf
  have hfn {t : ℂ} (ht : ‖t‖ ≤ R / ε) : ‖f t‖ ≤ a :=
    (hset ht).norm_unitLinearising_le hr hL (by omega) ((hproj ht).trans (by linarith))
  have hfm {t : ℂ} (ht : ‖t‖ ≤ R / ε) (σ w) : f t σ w ∈ G.lieC :=
    unitLinearising_apply_mem_lieC hG hr hL (by omega) (hN' ht)
      (unitProj_apply_mem_lieC hG hr hL (by omega) (hN' ht) (hqm t))
      ((hproj ht).trans (by linarith)) σ w
  have hfa : DifferentiableOn ℂ f (Metric.ball 0 (R / ε)) := fun t ht ↦ by
    have hnh : ∀ᶠ s in 𝓝 t, ‖s‖ ≤ R / ε := by
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs using (mem_ball_zero_iff.1 hs).le
    have ht' := (mem_ball_zero_iff.1 ht).le
    have hqa : AnalyticAt ℂ q t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    refine (analyticAt_unitLinearising_comp hr hL (by omega) (fun σ w ↦ hpa (σ, w) t)
      (analyticAt_unitProj_comp hL hr.lt_one.le (fun σ w ↦ hpa (σ, w) t) (fun c hc ↦ ?_)
        (fun c hc ↦ (hset ht').isUnit_unitQc hr hL (by omega) hc) hqa) (fun c hc ↦ ?_)
          (hnh.mono fun s hs ↦ (hproj hs).trans
            (by linarith))).differentiableAt.differentiableWithinAt
    · obtain ⟨u, A, h, -⟩ := hN' ht' c hc
      exact h.avgLoopsLtAt hr hL (by omega) (unitNearRadius_le_unitRadius hr.pos hL0)
    · exact hnh.mono fun s hs ↦ let ⟨u, A, h, _⟩ := hN' hs c hc; ⟨u, A, h⟩
  have h0 : ‖(0 : ℂ)‖ ≤ R / ε := by rw [norm_zero]; positivity
  have h1 : ‖(1 : ℂ)‖ ≤ R / ε := by rwa [norm_one, one_le_div hε]
  have hdiff : ‖f 1 - f 0‖ ≤ 2 * a / R * ε := by
    refine (Complex.norm_sub_le_two_mul_div_mul_norm_sub_of_norm_le hfa (by positivity)
      (fun w hw ↦ hfn (mem_ball_zero_iff.1 hw).le) (by simpa using h1) (hfn h1)).trans_eq ?_
    rw [sub_zero, norm_one]
    field_simp
  have hq0 : q 0 = B₀ := by simp [hq]
  have hq1 : q 1 = B := by simp [hq]
  have hf0 : ‖f 0‖ ≤ c₀ := by
    have h₁ : ‖unitProj r L (p 0) cs (q 0)‖ ≤ M * ‖B₀‖ := by
      rw [hMdef, ← hq0]
      exact (hset h0).norm_unitProj_le hr hL (by omega) (q 0)
    have h₂ := (hset h0).norm_unitLinearising_sub_le_div_six hr hL (by omega)
      ((hproj h0).trans (by linarith : a / 4 ≤ a))
    have h₃ : ‖f 0‖ ≤ ‖unitProj r L (p 0) cs (q 0)‖ + ‖f 0 - unitProj r L (p 0) cs (q 0)‖ := by
      simpa using norm_add_le (unitProj r L (p 0) cs (q 0)) (f 0 - unitProj r L (p 0) cs (q 0))
    have h₄ : ‖f 0 - unitProj r L (p 0) cs (q 0)‖ ≤ ‖unitProj r L (p 0) cs (q 0)‖ / 6 := h₂
    have := mul_nonneg (zero_le_one.trans hM) (norm_nonneg B₀)
    linarith
  have hcongr (cc) (hcc : cc ∈ cs) (b) (hb : b ∈ Form1.bondsIn (blockPair L cc.1 cc.2)) :
      p 1 b.1 b.2 = V b.1 b.2 := hp₁ b (hT cc hcc b hb)
  refine ⟨fun c hc ↦ ?_, ?_, fun b hb ↦ ?_⟩
  · obtain ⟨u, A, h, -⟩ := hN hε.le hεR hV c hc
    exact ⟨_, hrad, u, A, h⟩
  · have : unitProj r L V cs B = unitProj r L (p 1) cs (q 1) := by
      rw [hq1]
      exact (DFunLike.congr_fun (unitProj_congr_config (V := p 1) (V' := V) hL (by omega)
        fun c hc σ w hw hw' ↦ hcongr c hc (σ, w) ⟨hw, hw'⟩) B).symm
    rw [this]
    exact (hproj h1).trans_lt (by linarith)
  · have key := hprod (T := T) (V := V₀) (W := p 1) (B := fun b ↦ f 0 b.1 b.2)
      (B' := fun b ↦ f 1 b.1 b.2) hε.le (δ := 2 * a / R * ε) (by positivity) (by linarith)
      (fun b _ ↦ ⟨hfm h0 _ _, (Form1.norm_apply_le _ _ _).trans hf0⟩)
      (fun b _ ↦ ⟨hfm h1 _ _, (Form1.norm_apply_le (f 1 - f 0) _ _).trans hdiff⟩)
      ((hp 1).mono subset_rfl (by rw [norm_one, one_mul])) b hb
    have e₁ : linearisedMove r L cs V B b.1 b.2 = linearisedMove r L cs (p 1) (q 1) b.1 b.2 := by
      rw [hq1]
      exact linearisedMove_apply_congr hL hm (hp₁ b hb).symm fun c hc b hb ↦ (hcongr c hc b hb).symm
    have e₀ : linearisedMove r L cs V₀ B₀ = linearisedMove r L cs (p 0) (q 0) := by rw [hq0, hp₀]
    obtain ⟨X, hX, hXn, hXe⟩ := key
    refine ⟨X, hX, hXn.trans_eq (by ring), ?_⟩
    rw [e₁, e₀]
    refine hXe.trans ?_
    rw [← hp₀]
    rfl

end CoreLean.WilsonLoop
