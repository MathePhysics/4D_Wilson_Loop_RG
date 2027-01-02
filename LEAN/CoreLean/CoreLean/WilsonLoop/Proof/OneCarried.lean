module

public import CoreLean.WilsonLoop.Proof.CarriedDisc
public import CoreLean.WilsonLoop.Proof.CarriedStepBounds
public import CoreLean.WilsonLoop.Proof.InductiveStepData
public import CoreLean.WilsonLoop.Proof.OneCarriedReduction
import CoreLean.WilsonLoop.Proof.LoopGaps
import CoreLean.WilsonLoop.Proof.LoopLengths
import CoreLean.WilsonLoop.Proof.SlowGaugeBox
import CoreLean.WilsonLoop.Proof.StepTransportMove
import CoreLean.WilsonLoop.Proof.TransportStopping

/-!
# One carried insertion — [WL] `prop:one-carried`

## Main definitions

* `carriedPlainFactor`, `carriedCutoff` and `TermGroup.carriedDiameter` are `c_pl`, `μ_c`
  and `δ_W` of [WL] `eq:excess-plain`, `eq:excess-covariant` and `eq:carried-sizes`.

## Main statements

* `PairOn.HolomorphicOn.enorm_sub_le_of_carried` is the Schwarz estimate between the real
  background and a carried pair, for any holomorphic function on the neighbourhood of the step;
  `PairOn.HolomorphicOn.norm_sub_le_of_carried` is its form with a real bound.
* `CarriedStepBounds.radiusFactor_bounds` gives the ratios `eq:carried-ratios`. The tests of the
  field, current and curvature in the two Schwarz steps are `le_carriedPlainFactor_mul_div_two` and
  `five_mul_le_div_carriedCutoff` with the lemmas after them.
* `ParameterConstants.TubeSetting.enorm_insertion_le` bounds an insertion on a later
  neighbourhood, even before the generation threshold.
* `FullDressedLoopForm.IsFullyDressed.enorm_insertion_sub_le` gives the plain excess.
* `FullDressedLoopForm.IsFullyDressed.enorm_insertion_le_two_mul_of_reduced` gives the
  covariant excess from the reduced endpoint.
* `ParameterConstants.ChainRunSetting.eventually_termGroup_hasReducedPair` gives a reduced
  endpoint along the run for all covariant insertions of the group. Its specialization
  `ParameterConstants.ChainRunSetting.eventually_hasReducedPair` applies to the given form.

## Implementation notes

The strong class records the supremum on the domain of production, which suffices for
the discs and is bounded by the recorded size. The full space of a step is still data.
For that space we only use the defining bound at a member of the space.
We retain the outer variables in the plain estimate. The gauge argument concerns the
term without large fields, with outer variables zero.

## References

[WL] `lem:space-inclusion`, `prop:one-carried`, `eq:reduced-datum`, `eq:production-space`.
-/

@[expose] public section

open Finset Filter
open scoped Topology Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N L k m : ℕ} {G : GaugeGroup N} {Λ β₀ Kf cG : ℝ}
  {κ : Type*} [DecidableEq κ] {d : κ → ℕ}

/-- [WL] `eq:excess-plain`, the larger of the phase and curvature factors. -/
def carriedPlainFactor (L : ℕ) (cF cG : ℝ) : ℝ := max 2 (8 * cG / (cF * L))

/-- The cutoff `μ_c` of [WL] `eq:excess-covariant`. -/
def carriedCutoff (M : ℕ) (cF cG : ℝ) : ℝ := min (1 / 2) (cF * M / cG)

/-- [WL] `eq:carried-ratios`: the quadratic factor gains another inverse power,
and the threshold bounds the linear factor. -/
theorem CarriedStepBounds.radiusFactor_bounds {S : Scales} {j : ℕ} {X : Finset (Site S.size)}
    {U : Config N S.size} {q : PairOn N X} {A : Form1 N S.size} {a β cF : ℝ}
    (h : CarriedStepBounds G S β cF j (carriedRadiusFactor S.L β₀ Kf m 1 * a)
      (carriedRadiusFactor S.L β₀ Kf m 2 * a) U q A)
    (ha : 0 < a) (hm : generationThreshold S.L β₀ Kf ≤ m) :
    0 < carriedRadiusFactor S.L β₀ Kf m 1 ∧ carriedRadiusFactor S.L β₀ Kf m 1 ≤ 1 / 20 ∧
      carriedRadiusFactor S.L β₀ Kf m 2 = carriedRadiusFactor S.L β₀ Kf m 1 * ((S.L : ℝ) ^ m)⁻¹ ∧
      carriedRadiusFactor S.L β₀ Kf m 2 ≤ carriedRadiusFactor S.L β₀ Kf m 1 / S.L := by
  obtain ⟨_, h₀, h₁, _⟩ := h.rep.size
  have hr : 0 < carriedRadiusFactor S.L β₀ Kf m 1 := pos_of_mul_pos_left (h₀.trans_lt h₁) ha.le
  have he : carriedRadiusFactor S.L β₀ Kf m 2 =
      carriedRadiusFactor S.L β₀ Kf m 1 * ((S.L : ℝ) ^ m)⁻¹ := by
    simp only [carriedRadiusFactor, pow_one, sq, mul_assoc]
  have hL : (1 : ℝ) < S.L := by exact_mod_cast S.one_lt_L
  refine ⟨hr, (isLeast_generationThreshold S.one_lt_L _ _).1.2 m hm, he, ?_⟩
  rw [he, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ hr.le
  exact inv_anti₀ (by linarith)
    (le_self_pow₀ hL.le (Nat.one_le_iff_ne_zero.mp
      ((one_le_generationThreshold S.one_lt_L _ _).trans hm)))

/-- The test of the field for the reciprocal radius `c_pl r / 2` in [WL] `eq:excess-plain`. -/
theorem le_carriedPlainFactor_mul_div_two {cF r : ℝ} (hr : 0 ≤ r) :
    r ≤ carriedPlainFactor L cF cG * r / 2 := by
  linarith only [mul_le_mul_of_nonneg_right (le_max_left 2 (8 * cG / (cF * L))) hr,
    show carriedPlainFactor L cF cG * r = max 2 (8 * cG / (cF * L)) * r from rfl]

/-- The test of the current for the reciprocal radius `c_pl r / 2` in [WL] `eq:excess-plain`, with
the bound `s ≤ r / L` for the numbers of the current. -/
theorem three_mul_le_carriedPlainFactor_mul_div_two {cF r s : ℝ} (hL : 3 ≤ L) (hr : 0 ≤ r)
    (hs : s ≤ r / L) : 3 * s ≤ carriedPlainFactor L cF cG * r / 2 := by
  have hL : (3 : ℝ) ≤ L := by exact_mod_cast hL
  rw [le_div_iff₀ (by linarith only [hL])] at hs
  refine le_trans ?_ (le_carriedPlainFactor_mul_div_two hr)
  rcases le_total s 0 with h | h
  · linarith only [h, hr]
  · linarith only [hs, mul_le_mul_of_nonneg_left hL h]

/-- The test of the curvature for the reciprocal radius `c_pl r / 2` in [WL] `eq:excess-plain`, with
the bound `s ≤ r / L` for the covariant differences. -/
theorem four_mul_mul_le_mul_carriedPlainFactor {cF r s : ℝ} (hL : 0 < L) (hcF : 0 < cF)
    (hcG : 0 ≤ cG) (hr : 0 ≤ r) (hs : s ≤ r / L) :
    4 * cG * s ≤ cF * (carriedPlainFactor L cF cG * r / 2) := by
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast hL
  have hb : 8 * cG ≤ carriedPlainFactor L cF cG * (cF * L) :=
    (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  rw [le_div_iff₀ hL₀] at hs
  refine le_of_mul_le_mul_right ?_ hL₀
  linarith only [mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * cG),
    mul_le_mul_of_nonneg_right hb hr]

/-- The cutoff `μ_c` of [WL] `eq:excess-covariant` is positive. -/
theorem carriedCutoff_pos {M : ℕ} {cF : ℝ} (hM : 0 < M) (hcF : 0 < cF) (hcG : 0 < cG) :
    0 < carriedCutoff M cF cG := lt_min (by norm_num) (by positivity)

/-- The test of the field for the reciprocal radius `10 r δ / μ_c` in [WL] `eq:excess-covariant`,
for a reduced pair with the bound `5 r δ` for the field. -/
theorem five_mul_le_div_carriedCutoff {M : ℕ} {cF r δ : ℝ} (hμ : 0 < carriedCutoff M cF cG)
    (hr : 0 ≤ r) (hδ : 0 ≤ δ) : 5 * r * δ ≤ 10 * r * δ / carriedCutoff M cF cG := by
  have hμ₁ : carriedCutoff M cF cG ≤ 1 / 2 := min_le_left _ _
  rw [le_div_iff₀ hμ]
  linarith only [mul_le_mul_of_nonneg_left hμ₁ (mul_nonneg hr hδ), mul_nonneg hr hδ]

/-- The test of the current for the reciprocal radius `10 r δ / μ_c` in [WL] `eq:excess-covariant`,
for a reduced pair with the bound `2 s` for the numbers of the current and `2 M s ≤ r δ`. -/
theorem three_mul_le_div_carriedCutoff {M : ℕ} {cF r s δ : ℝ} (hM : 1 ≤ M)
    (hμ : 0 < carriedCutoff M cF cG) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (hgain : 2 * (M : ℝ) * s ≤ r * δ) :
    3 * (2 * s) ≤ 10 * r * δ / carriedCutoff M cF cG := by
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hμ₁ : carriedCutoff M cF cG ≤ 1 / 2 := min_le_left _ _
  rw [le_div_iff₀ hμ]
  linarith only [mul_le_mul_of_nonneg_left hμ₁ hs, hgain, mul_le_mul_of_nonneg_right hM hs,
    mul_nonneg hr hδ]

/-- The test of the curvature for the reciprocal radius `10 r δ / μ_c` in [WL]
`eq:excess-covariant`, for a reduced pair with the bound `2 s` for the covariant differences and
`2 M s ≤ r δ`. -/
theorem four_mul_mul_le_mul_div_carriedCutoff {M : ℕ} {cF r s δ : ℝ} (hcF : 0 ≤ cF) (hcG : 0 < cG)
    (hμ : 0 < carriedCutoff M cF cG) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (hgain : 2 * (M : ℝ) * s ≤ r * δ) :
    4 * cG * (2 * s) ≤ cF * (10 * r * δ / carriedCutoff M cF cG) := by
  have hμF : carriedCutoff M cF cG * cG ≤ cF * M := (le_div_iff₀ hcG).mp (min_le_right _ _)
  rw [← mul_div_assoc, le_div_iff₀ hμ]
  linarith only [mul_le_mul_of_nonneg_right hμF hs, mul_le_mul_of_nonneg_left hgain hcF,
    mul_nonneg hcF (mul_nonneg hr hδ)]

/-- The Schwarz term `4 η`, `η = 10 r δ / μ`, is at most the excess of [WL] `eq:excess-covariant`:
the term `13 L^{-m}` and the exponential only weaken the bound. -/
theorem four_mul_le_covariantExcess (m : ℕ) {r δ μ t : ℝ} (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hμ : 0 ≤ μ)
    (ht : 0 ≤ t) :
    2 * (2 * (10 * r * δ / μ)) ≤
      r * (40 * δ / μ + 13 * ((L : ℝ) ^ m)⁻¹) * Real.exp t := by
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (Real.one_le_exp ht))
  rw [mul_add]
  exact le_add_of_le_of_nonneg (by apply le_of_eq; ring) (by positivity)

section Carried

variable {S : Scales} {j : ℕ} {X : Finset (Site S.size)} {V : GField G S.size} {p q : PairOn N X}
  {A : Form1 N S.size} {a β cF r s η : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : PairOn N X → E} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- The common Schwarz estimate of [WL] `prop:one-carried` for a holomorphic function bounded by
`M` on the neighbourhood of the step about `V`. The pair `p` has the real background `V` as its
first entry, and `q` satisfies the bounds `r a` for the field and `s a` for the other numbers.
The reciprocal radius `η` is any number meeting the three tests for the field, current and
curvature. -/
theorem PairOn.HolomorphicOn.enorm_sub_le_of_carried {M : ℝ≥0∞} (hG : G.LieInput)
    (hf : PairOn.HolomorphicOn G (stepNbhd G S β cF j a V.toConfig X) f)
    (hb : ∀ y ∈ stepNbhd G S β cF j a V.toConfig X, ‖f y‖ₑ ≤ M)
    (ha : 0 < a) (hcG : 0 ≤ cG) (hcF : 0 ≤ cF)
    (hcurv : HasCarriedCurvature S j X V.toConfig a cF cG)
    (hp : p ∈ stepNbhd G S β cF j a V.toConfig X) (hpU : ∀ b, p.U b = V.toConfig b.1.1 b.1.2)
    (hpJ : HasDivergenceSize G S V.toConfig X j β (s * a) p.J)
    (hq : CarriedStepBounds G S β cF j (r * a) (s * a) V.toConfig q A)
    (hr : r ≤ 1) (hη : 0 < η) (hrη : r ≤ η) (hsη : 3 * s ≤ η) (hdη : 4 * cG * s ≤ cF * η) :
    ‖f q - f p‖ₑ ≤ ENNReal.ofReal (2 * η) * M := by
  have hq' : q ∈ stepNbhd G S β cF j a V.toConfig X :=
    stepNbhd_mono (mul_le_of_le_one_left ha.le hr) hcF hq.mem_stepNbhd
  refine PairOn.HolomorphicOn.enorm_sub_le_of_stepLine (V := V)
    hG hf hb hpU hq.rep (hb p hp) (hb q hq') hη ?_
  obtain ⟨_, hp⟩ := hp
  obtain ⟨_, h₀, hlt, hsize⟩ := hq.size
  have hs := nonneg_of_mul_nonneg_left (h₀.trans hlt.le) ha
  exact fun hη' _ hz ↦ PairOn.stepLine_mem_stepNbhd hG ha hcG hcF hs hcurv hq.rep
    (fun x μ ν hx ↦ (hq.grad_lt x μ ν hx).le) hp.J_mem hpJ (hsize.mono_const hlt.le)
    hrη hsη hdη hη hη' hz

/-- The estimate `PairOn.HolomorphicOn.enorm_sub_le_of_carried` with a real bound `M`
([WL] `prop:one-carried`). -/
theorem PairOn.HolomorphicOn.norm_sub_le_of_carried {M : ℝ} (hG : G.LieInput)
    (hf : PairOn.HolomorphicOn G (stepNbhd G S β cF j a V.toConfig X) f)
    (hb : ∀ y ∈ stepNbhd G S β cF j a V.toConfig X, ‖f y‖ ≤ M)
    (ha : 0 < a) (hcG : 0 ≤ cG) (hcF : 0 ≤ cF)
    (hcurv : HasCarriedCurvature S j X V.toConfig a cF cG)
    (hp : p ∈ stepNbhd G S β cF j a V.toConfig X) (hpU : ∀ b, p.U b = V.toConfig b.1.1 b.1.2)
    (hpJ : HasDivergenceSize G S V.toConfig X j β (s * a) p.J)
    (hq : CarriedStepBounds G S β cF j (r * a) (s * a) V.toConfig q A)
    (hr : r ≤ 1) (hη : 0 < η) (hrη : r ≤ η) (hsη : 3 * s ≤ η) (hdη : 4 * cG * s ≤ cF * η) :
    ‖f q - f p‖ ≤ 2 * η * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb p hp)
  have h := hf.enorm_sub_le_of_carried hG (M := ENNReal.ofReal M)
    (fun y hy ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb y hy))
    ha hcG hcF hcurv hp hpU hpJ hq hr hη hrη hsη hdη
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h

end Carried

section Run

variable {PC : ParameterConstants L} (T : PC.TubeSetting) (x : ℕ → ℝ)
  (c : DressedRunConstants Λ PC.A₁ PC.p₀) {j₀ : ℕ}
  (E : Ensemble (T.cubeSystem.cellNum j₀) G)
  {t : CoreTerm T.cubeSystem G k} {γ : κ → List (Bond T.cubeSystem.size)}
  (F : FullDressedLoopForm t γ (d := d)) (W : TermGroup T.cubeSystem γ t.label.ord_le)

/-- [WL] `prop:one-carried`(iii) on the neighbourhoods of the run, for every later step
`n`. Only `lem:space-inclusion`(i) and membership of the real base at production are needed. -/
theorem ParameterConstants.TubeSetting.enorm_insertion_le (hq₀ : 0 ≤ PC.q₀)
    {n : ℕ} (hjn : W.1.val + 1 ≤ n) (hn : n ≤ T.k)
    {V : GField G T.cubeSystem.size} {o} (hV : (V, o) ∈ F.realConf (W.1 + 1))
    {q : PairOn N (W.2.dependenceSet (8 * T.cubeSystem.M))}
    (hq : q ∈ stepNbhd G T.cubeSystem.toScales c.βd c.cF n
      (T.runBounds c x E n).stepRadius V.toConfig (W.2.dependenceSet (8 * T.cubeSystem.M))) :
    ‖F.insertion W q o‖ₑ ≤ F.productionSup c.toDressedLoopConstants (T.runBounds c x E) W := by
  exact F.enorm_insertion_le_productionSup c.toDressedLoopConstants (T.runBounds c x E)
    (p := (q, o)) ⟨V, hV, T.stepNbhd_runBounds_subset x c E hq₀ hjn hn _ _ hq⟩

end Run

variable {C : CubeSystem} {t : CoreTerm C G k} {γ : κ → List (Bond C.size)}

/-- The side of the enclosing cube in units of the later step ([WL] `eq:carried-sizes`). -/
def TermGroup.carriedDiameter {hk : k ≤ C.k} (W : TermGroup C γ hk) (Λ : ℝ) (m : ℕ) : ℝ :=
  2 * unitConstant Λ * C.M * ((C.L : ℝ) ^ m)⁻¹ * W.2.size

omit [DecidableEq κ] in
/-- `L^{-m} ≤ δ_W` ([WL] `eq:carried-sizes`). -/
theorem TermGroup.inv_pow_le_carriedDiameter {hk : k ≤ C.k} (W : TermGroup C γ hk) (hΛ : 1 ≤ Λ)
    (m : ℕ) : ((C.L : ℝ) ^ m)⁻¹ ≤ W.carriedDiameter Λ m := by
  have hM : (1 : ℝ) ≤ C.M := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero C.eM C.L_pos.ne')
  have hu := one_le_unitConstant hΛ
  have h : 1 ≤ 2 * unitConstant Λ * C.M := by
    linarith only [hu, mul_le_mul hu hM zero_le_one (zero_le_one.trans hu)]
  have h₀ : 0 ≤ ((C.L : ℝ) ^ m)⁻¹ := by positivity
  exact (le_mul_of_one_le_left h₀ h).trans
    (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans h) h₀) W.2.one_le_size)

omit [DecidableEq κ] in
/-- `2 M L^{-m} ≤ δ_W` ([WL] `eq:carried-sizes`). -/
theorem TermGroup.two_mul_mul_inv_pow_le_carriedDiameter {hk : k ≤ C.k} (W : TermGroup C γ hk)
    (hΛ : 1 ≤ Λ) (m : ℕ) : 2 * C.M * ((C.L : ℝ) ^ m)⁻¹ ≤ W.carriedDiameter Λ m := by
  have hu := one_le_unitConstant hΛ
  unfold TermGroup.carriedDiameter
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) W.2.one_le_size)
  gcongr
  linarith only [hu]

/-- **The side of the box about a carried group** ([WL] `prop:one-carried`(ii), `eq:carried-sizes`):
with the radius `R = #X_W M L^j + 8 M`, `j = j_W`, the side `2 R` is at most `(9/8) δ_W` in the
units of the step `j + m`, if the geometric size of the group is at most `u_⋆ σ(W)`.  The `8 M`
costs the `1/8`, as `u_⋆ ≥ 2⁸`. -/
theorem TermGroup.two_mul_boxRadius_le_carriedDiameter {hk : k ≤ C.k}
    (W : TermGroup C γ hk) (hΛ : 1 ≤ Λ) (hsize : W.2.geomSize C.M ≤ unitConstant Λ * W.2.size)
    (m : ℕ) :
    2 * ((#W.2.domain * (C.groupGrid hk W.1).side + 8 * C.M : ℕ) : ℝ) *
      (C.toScales.spacing 0 / C.toScales.spacing (W.1 + 1 + m)) ≤
        9 / 8 * W.carriedDiameter Λ m := by
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have hj : (1 : ℝ) ≤ (C.L : ℝ) ^ (W.1.val + 1) := one_le_pow₀ hL
  have hX := (W.2.card_domain_le_geomSize C.M).trans hsize
  have hu : 256 ≤ unitConstant Λ * W.2.size := by
    have h₁ : (256 : ℝ) ≤ unitConstant Λ := by unfold unitConstant; linarith only [hΛ]
    exact h₁.trans (le_mul_of_one_le_right (by linarith only [h₁]) W.2.one_le_size)
  have hside : (C.groupGrid hk W.1).side = C.M * C.L ^ (W.1.val + 1) := C.pi_side _
  have hη : C.toScales.spacing 0 / C.toScales.spacing (W.1 + 1 + m) =
      ((C.L : ℝ) ^ (W.1.val + 1))⁻¹ * ((C.L : ℝ) ^ m)⁻¹ := by
    rw [Scales.spacing_zero_div_spacing, pow_add, mul_inv]
  rw [hside, hη, TermGroup.carriedDiameter]
  set q := (C.L : ℝ) ^ (W.1.val + 1)
  set a := unitConstant Λ * W.2.size
  have hq : 0 < q := zero_lt_one.trans_le hj
  have hMm : (0 : ℝ) ≤ C.M * ((C.L : ℝ) ^ m)⁻¹ := by positivity
  have key : (#W.2.domain : ℝ) + 8 * q⁻¹ ≤ 9 / 8 * a := by
    linarith only [hX, hu, inv_le_one_of_one_le₀ hj]
  calc _ = 2 * (C.M * ((C.L : ℝ) ^ m)⁻¹) * (#W.2.domain + 8 * q⁻¹) := by
        push_cast
        rw [show (C.L : ℝ) ^ (W.1.val + 1) = q from rfl]
        field_simp
    _ ≤ 2 * (C.M * ((C.L : ℝ) ^ m)⁻¹) * (9 / 8 * a) := by gcongr
    _ = _ := by ring

/-- The step norm bounds the insertion at each member of the space of the step
([WL] `def:dressed-loop`(vii)). -/
theorem DressedLoopForm.enorm_insertion_le_stepNorm
    (F : DressedLoopForm t γ (d := d)) (W : TermGroup C γ t.label.ord_le)
    {p} (hp : p ∈ F.stepSpace) :
    ‖F.insertion W (p.1.restrict (subset_univ _)) p.2‖ₑ ≤ F.stepNorm W := by
  exact le_iSup₂ (f := fun p (_ : p ∈ F.stepSpace) ↦
    ‖F.insertion W (p.1.restrict (subset_univ _)) p.2‖ₑ) p hp

namespace FullDressedLoopForm

variable {F : FullDressedLoopForm t γ (d := d)} {W : TermGroup C γ t.label.ord_le}
  {V : GField G C.size} {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
  {p q : PairOn N (W.2.dependenceSet (8 * C.M))}

local notation "jW" => (Fin.val (Sigma.fst W) + 1)
local notation "XW" => InsertionGroup.dependenceSet (TaggedGroup.toInsertionGroup (Sigma.snd W))
  (8 * C.M)
local notation "aW" => DressedLoopBounds.stepRadius (bs jW)

namespace IsFullyDressed

variable [Fintype κ] [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {π : ∀ i, UnitaryRep G (d i)} {u : ℂ} {hG : G.LieInput}
  {o : (j : ℕ) → Form1 N (C.cellNum j)} {A B : Form1 N C.size} {r s η : ℝ}

/-- The Schwarz estimate `PairOn.HolomorphicOn.enorm_sub_le_of_carried` of [WL]
`prop:one-carried` for the insertion of a group, for any reciprocal radius meeting the three
tests for the field, current and curvature. -/
theorem enorm_insertion_sub_le_of_bounds (h : F.IsFullyDressed π c bs u hG)
    (hW : W ∈ F.groups) (hV : (V, o) ∈ F.realConf jW)
    (ha : 0 < aW) (hcG : 0 ≤ cG)
    (hcurv : HasCarriedCurvature C.toScales jW XW V.toConfig aW c.cF cG)
    (hp : p ∈ W.productionNbhd c bs V) (hpU : ∀ b, p.U b = V.toConfig b.1.1 b.1.2)
    (hpJ : HasDivergenceSize G C.toScales V.toConfig XW jW c.βd (s * aW) p.J)
    (hq : CarriedStepBounds G C.toScales c.βd c.cF jW (r * aW) (s * aW) V.toConfig q A)
    (hr : r ≤ 1) (hη : 0 < η) (hrη : r ≤ η) (hsη : 3 * s ≤ η)
    (hdη : 4 * cG * s ≤ c.cF * η) :
    ‖F.insertion W q o - F.insertion W p o‖ₑ ≤
      ENNReal.ofReal (2 * η) * F.productionSup c bs W := by
  exact (h.holomorphicOn_insertion W hW (V, o) hV).enorm_sub_le_of_carried hG
    (fun y hy ↦ F.enorm_insertion_le_productionSup c bs (p := (y, o)) ⟨V, hV, hy⟩)
    ha hcG c.cF_pos.le hcurv hp hpU hpJ hq hr hη hrη hsη hdη

local notation "R₁" => carriedRadiusFactor C.L β₀ Kf m 1
local notation "R₂" => carriedRadiusFactor C.L β₀ Kf m 2

/-- [WL] `prop:one-carried`(i), `eq:excess-plain`. Both pairs have the bounds of
`lem:space-inclusion`(iii). The first entry of the real pair is the background. -/
theorem enorm_insertion_sub_le (h : F.IsFullyDressed π c bs u hG)
    (hW : W ∈ F.groups) (hV : (V, o) ∈ F.realConf jW)
    (ha : 0 < aW) (hcG : 0 ≤ cG)
    (hcurv : HasCarriedCurvature C.toScales jW XW V.toConfig aW c.cF cG)
    (hm : generationThreshold C.L β₀ Kf ≤ m)
    (hp : CarriedStepBounds G C.toScales c.βd c.cF jW (R₁ * aW) (R₂ * aW) V.toConfig p B)
    (hpU : ∀ b, p.U b = V.toConfig b.1.1 b.1.2)
    (hq : CarriedStepBounds G C.toScales c.βd c.cF jW (R₁ * aW) (R₂ * aW) V.toConfig q A) :
    ‖F.insertion W q o - F.insertion W p o‖ₑ ≤
      ENNReal.ofReal (carriedPlainFactor C.L c.cF cG * R₁) * F.productionSup c bs W := by
  obtain ⟨hr, hr₁, -, h₂⟩ := hp.radiusFactor_bounds ha hm
  have hr' : R₁ ≤ 1 := by linarith
  have he := le_carriedPlainFactor_mul_div_two (L := C.L) (cF := c.cF) (cG := cG) hr.le
  obtain ⟨_, -, hj, hJ⟩ := hp.size
  rw [← mul_div_cancel₀ (carriedPlainFactor C.L c.cF cG * R₁) (by norm_num : (2 : ℝ) ≠ 0)]
  exact h.enorm_insertion_sub_le_of_bounds hW hV ha hcG hcurv
    (stepNbhd_mono (mul_le_of_le_one_left ha.le hr') c.cF_pos.le hp.mem_stepNbhd) hpU
    (hJ.mono_const hj.le) hq hr' (hr.trans_le he) he
    (three_mul_le_carriedPlainFactor_mul_div_two C.three_le_L hr.le h₂)
    (four_mul_mul_le_mul_carriedPlainFactor C.L_pos c.cF_pos hcG hr.le h₂)

local notation "δW" => W.carriedDiameter Λ m
local notation "μc" => carriedCutoff C.M c.cF cG

/-- [WL] `prop:one-carried`(ii), `eq:excess-covariant`, after the gauge reduction. -/
theorem enorm_insertion_le_two_mul_of_reduced (h : F.IsFullyDressed π c bs u hG)
    (hW : F.IsDeviationSpecies W) (hV : (V, 0) ∈ F.realConf jW)
    (hΛ : 1 ≤ Λ) (ha : 0 < aW) (hcG : 0 < cG)
    (hcurv : HasCarriedCurvature C.toScales jW XW V.toConfig aW c.cF cG)
    (hm : generationThreshold C.L β₀ Kf ≤ m)
    (hp : CarriedStepBounds G C.toScales c.βd c.cF jW (R₁ * aW) (R₂ * aW) V.toConfig p B)
    (hpU : ∀ b, p.U b = V.toConfig b.1.1 b.1.2)
    (hδ : δW ≤ μc) (hred : F.HasReducedPair c bs W V q R₁ R₂ δW) :
    ‖F.insertion W q 0‖ₑ ≤ 2 * ‖F.insertion W p 0‖ₑ +
      ENNReal.ofReal (R₁ * (40 * δW / μc + 13 * ((C.L : ℝ) ^ m)⁻¹) *
        Real.exp (c.ν * W.2.size / 8192)) * F.productionSup c bs W := by
  obtain ⟨hr, hr₁, he, -⟩ := hp.radiusFactor_bounds ha hm
  have hlo := W.two_mul_mul_inv_pow_le_carriedDiameter hΛ m
  have hcF := c.cF_pos
  obtain ⟨hδ₀, hs⟩ : 0 < δW ∧ 0 < R₂ := by
    have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
    exact ⟨lt_of_lt_of_le (by positivity) (W.inv_pow_le_carriedDiameter hΛ m),
      he.symm ▸ mul_pos hr (by positivity)⟩
  have hM : 1 ≤ C.M := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero C.eM C.L_pos.ne')
  have hμ := carriedCutoff_pos (cG := cG) hM hcF hcG
  have hgain : 2 * (C.M : ℝ) * R₂ ≤ R₁ * δW := by
    rw [he]
    linarith only [mul_le_mul_of_nonneg_left hlo hr.le]
  obtain ⟨q', A', hq', hnorm⟩ := hred
  obtain ⟨_, -, hj, hJ⟩ := hp.size
  have hdiff := h.enorm_insertion_sub_le_of_bounds hW.1 hV ha hcG.le hcurv
    (stepNbhd_mono (mul_le_of_le_one_left ha.le (by linarith : R₁ ≤ 1)) hcF.le hp.mem_stepNbhd)
    hpU (hJ.mono_const (hj.le.trans (by linarith only [mul_pos hs ha]))) hq'
    (by linarith only [mul_le_mul hr₁ (hδ.trans (min_le_left _ _)) hδ₀.le (by norm_num)])
    (by positivity) (five_mul_le_div_carriedCutoff hμ hr.le hδ₀.le)
    (three_mul_le_div_carriedCutoff hM hμ hr.le hδ₀.le hs.le hgain)
    (four_mul_mul_le_mul_div_carriedCutoff hcF.le hcG hμ hr.le hδ₀.le hs.le hgain)
  refine hnorm.trans ?_
  have ht := eNorm_add_le (F.insertion W p 0) (F.insertion W q' 0 - F.insertion W p 0)
  rw [add_sub_cancel] at ht
  refine (mul_le_mul_right (ht.trans (add_le_add le_rfl hdiff)) 2).trans ?_
  rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (four_mul_le_covariantExcess (L := C.L) m hr.le hδ₀.le hμ.le
      (by have := W.2.size_nonneg; have := c.ν_pos; positivity))) bot_le)

end IsFullyDressed

end FullDressedLoopForm

namespace ParameterConstants.ChainRunSetting

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier] [NeZero N] [NeZero L]

/-- **The gauge of a carried insertion** ([WL] `prop:one-carried`(ii), "the gauge", with
`lem:background-gauge` and `thm:minimiser`(iii)): for a bound `b > 0` fixed before the coupling, a
real configuration `V` of the term without large fields at the step `n + 1` has a gauge transform
by a `G`-valued `v` which is slowly varying on a box: `V^v = e^{iζ}` with `‖ζ‖ ≤ b L^{-(n+1)}` and
differences at most `b L^{-2(n+1)}`.  The box contains `X_W^+` with its bonds and the bonds at `x_W`
in the positive directions, and its side is at most `(9/8) δ_W L^{n+1}`; the cube `Q_W` of [WL] has
the side `δ_W L^{n+1}`.  In [WL] the numbers are `b̂ L^{-(n+1)}` and
`b̂ L^{-2(n+1)}`, with `b̂` small with the coupling. -/
theorem eventually_exists_isSlowGauge (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (hΛ : 2 ≤ Λ)
    (c₀ : DressedLoopConstants Λ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc) (l : ℕ)
      (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - l)) G) (n : ℕ)
      (hn : n + 1 ≤ Z.k) (γs : StoppingCouplingBound)
      (c : DressedRunConstants Λ C.A₁ C.p₀) (_ : c.toDressedLoopConstants = c₀)
      (D : Z.InductiveStepData Λ γs c l E n hn) (i) (W) (m : ℕ) (V : GField G Z.scales.size),
      D.newTerm.label.NoLargeFields → (D.oldForm i).IsDeviationSpecies W →
      W.1.val + 1 + m = n + 1 → W.carriedDiameter Λ m ≤ 1 / 2 →
      (V, 0) ∈ D.newTerm.realPoints →
      ∃ (v : GaugeTransform G.carrier Z.scales.size) (B : LatticeBox Z.scales.size)
        (ζ : Form1 N Z.scales.size),
        (∀ x ∈ W.2.dependenceSet (8 * Z.setting.cubeSystem.M), x ∈ B.sites) ∧
        (∀ e ∈ bondsIn (W.2.dependenceSet (8 * Z.setting.cubeSystem.M)),
          B.IsBond ⟨e.2, e.1, true⟩) ∧
        (∀ I ∈ W.2.intervals, ∀ μ, B.IsBond
          ⟨I.2.startSite (Z.setting.loopPath D.isLevel.le E I.1), μ, true⟩) ∧
        B.side * (Z.scales.spacing 0 / Z.scales.spacing (n + 1)) ≤
          9 / 8 * W.carriedDiameter Λ m ∧
        B.IsSlowGauge G (v • V).toConfig ζ
          (b * (Z.scales.spacing 0 / Z.scales.spacing (n + 1)))
          (b * (Z.scales.spacing 0 / Z.scales.spacing (n + 1)) ^ 2) := by
  -- the gauge does not use the conditions on the exponents
  have _ := hC
  filter_upwards [C.eventually_exists_isSlowGauge_backgroundField P eMc O Hc hb] with
    g hgauge hg Z l E n hn γs c hcc D i W m V hℓ hW hm hδ hV
  have hF := (D.isEnsembleFullyDressedAt_oldForm i).isFullyDressed
  have hside := W.two_mul_boxRadius_le_carriedDiameter (one_le_two.trans hΛ)
    (hF.geomSize_le W hW.1) m
  rw [hm] at hside
  -- the radius `R` of the box: `2 R ≤ L^{n+1}`, which is less than the period by two at least
  obtain ⟨R, hR⟩ : ∃ R, R = #W.2.domain * (Z.setting.cubeSystem.groupGrid
      (Nat.le_of_succ_le hn) W.1).side + 8 * Z.setting.cubeSystem.M := ⟨_, rfl⟩
  rw [← hR] at hside
  have hη₀ : 0 < Z.scales.spacing 0 / Z.scales.spacing (n + 1) :=
    div_pos (Z.scales.spacing_pos _) (Z.scales.spacing_pos _)
  have hRL : 2 * R ≤ L ^ (n + 1) := by
    have h₁ : 2 * (R : ℝ) * (Z.scales.spacing 0 / Z.scales.spacing (n + 1)) ≤ 1 := by
      linarith only [hside, hδ]
    rw [Scales.spacing_zero_div_spacing, ← div_eq_mul_inv, div_le_one (by
      have := Z.scales.L_pos; positivity)] at h₁
    exact_mod_cast h₁
  have hRn : 2 * R + 1 < Z.scales.size := by
    have h₁ : L ^ (n + 1) ≤ L ^ (Z.scales.mT + Z.scales.k) :=
      Nat.pow_le_pow_right Z.scales.L_pos (hn.trans (Nat.le_add_left _ _))
    have h₂ : 1 < L ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) Z.scales.one_lt_L
    change _ < 2 * L ^ (Z.scales.mT + Z.scales.k)
    omega
  obtain ⟨y, hXB, hXb, hx₀⟩ := W.2.toInsertionGroup.exists_ballBox (hF.isConnected_domain W hW.1)
    (Nat.mul_pos (by norm_num) (pow_pos Z.scales.L_pos _)) hR hRn
  -- the gauge on the box, at a transform of the trivial configuration and of a background
  obtain ⟨v, ζ, hU⟩ : ∃ (v : GaugeTransform G.carrier Z.scales.size) (ζ : Form1 N Z.scales.size),
      (ballBox y R hRn).IsSlowGauge G (v • V).toConfig ζ
        (b * (Z.scales.spacing 0 / Z.scales.spacing (n + 1)))
        (b * (Z.scales.spacing 0 / Z.scales.spacing (n + 1)) ^ 2) := by
    obtain ⟨w, h | ⟨x, hx, h⟩⟩ := hV
    · obtain rfl : V = w • 1 := congrArg Prod.fst h
      refine ⟨w⁻¹, 0, ?_⟩
      rw [inv_smul_smul, GField.toConfig_one]
      exact LatticeBox.isSlowGauge_one _ G (by positivity) (by positivity)
    · obtain rfl : V = w • D.newTerm.backgroundField x := congrArg Prod.fst h
      obtain ⟨v, ζ, hU⟩ := hgauge hg Z ⟨n + 1, hn, Nat.le_add_left _ _, D.newIndex, x, hx⟩ hℓ y R
        hRL hRn
      refine ⟨v * w⁻¹, ζ, ?_⟩
      rw [mul_smul, inv_smul_smul]
      exact hU
  refine ⟨v, ballBox y R hRn, ζ, hXB, hXb, hx₀, ?_, hU⟩
  simpa only [ballBox, Nat.cast_mul, Nat.cast_ofNat] using hside

/-- The gauge and path steps of [WL] `prop:one-carried`(ii), `eq:reduced-datum`, from the gauge
`eventually_exists_isSlowGauge`.
On the term without large fields, membership of `(V, 0)` at production is assumed here
(expected from `sec:carried-complex`(b)), as is membership of `q` in the enlarged later
neighbourhood on the fine lattice (expected from `lem:space-inclusion`(iii)). The former
is used only in the specialization to the old form. In `eq:radius-constant` we allow
any positive `B` with `4 B c_F c_𝖿 ≤ 1`. For fixed class constants `c₀` the threshold on
`g` is uniform in the ensemble. The representation enters through the stopping coupling
bound `γ_q ≤ γs₀(c_𝒞)` ([WL] `sec:results`, `eq:stopping-coupling`). The endpoint works
simultaneously for all covariant insertions as in [WL] `prop:torus-consistency`(iii). -/
theorem eventually_termGroup_hasReducedPair (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (hΛ : 2 ≤ Λ)
    (c₀ : DressedLoopConstants Λ) {ρ B : ℝ} (hc : ReductionConstants G ρ cG)
    (hB : 0 < B) (hcf : 4 * B * c₀.cF * c₀.cf ≤ 1) :
    ∃ γs₀ : StoppingCouplingBound, ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc) (l : ℕ)
      (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - l)) G) (n : ℕ)
      (hn : n + 1 ≤ Z.k) (γs : StoppingCouplingBound)
      (c : DressedRunConstants Λ C.A₁ C.p₀) (_ : c.toDressedLoopConstants = c₀)
      (D : Z.InductiveStepData Λ γs c l E n hn) (i) (W) (m : ℕ)
      (V : GField G Z.scales.size) (q : PairOn N (univ : Finset (Site Z.scales.size))),
      γs₀ E.repConst ^ (-2 : ℤ) ≤
        Z.setting.tube.stoppingCouplingInvSq (D.rg.stoppingIndex Z.gbar l) →
      D.newTerm.label.NoLargeFields → (D.oldForm i).IsDeviationSpecies W →
      W.1.val + 1 + m = n + 1 →
      generationThreshold L C.β₀ (C.runCarriedRadiusConstant c B) ≤ m →
      W.carriedDiameter Λ m ≤ carriedCutoff Z.setting.cubeSystem.M c.cF cG →
      (V, 0) ∈ D.newTerm.realPoints → (V, 0) ∈ (D.oldForm i).realConf (W.1 + 1) →
      q ∈ stepNbhd G Z.scales c.βd c.cF (n + 1)
        (C.runCarriedRadiusConstant c B * (Z.setting.runBounds c Z.run.x E (n + 1)).stepRadius)
        V.toConfig univ →
      W.HasReducedPair (fun i ↦ E.loops[i].2.toUnitaryRep) c.toDressedLoopConstants
        (Z.setting.runBounds c Z.run.x E) V (q.restrict (subset_univ _))
        (carriedRadiusFactor L C.β₀ (C.runCarriedRadiusConstant c B) m 1)
        (carriedRadiusFactor L C.β₀ (C.runCarriedRadiusConstant c B) m 2)
        (W.carriedDiameter Λ m) := by
  -- the constant `K_𝖿`, fixed before the coupling
  obtain ⟨K, hK⟩ : ∃ K, K = carriedRadiusConstant (C.Cα₁ / C.Cα₀) B c₀.cF c₀.cf := ⟨_, rfl⟩
  have hK₁ : 1 ≤ K := hK ▸ one_le_carriedRadiusConstant (div_pos C.Cα₁_pos C.Cα₀_pos)
    (by have := c₀.cF_pos; have := c₀.cf_pos; positivity) hcf
  have hK₀ : 0 < K := zero_lt_one.trans_le hK₁
  have hθ := hc.reductionThreshold_pos
  obtain ⟨γs₀, hγs₀⟩ := StoppingCouplingBound.exists_mul_mul_sqrt_le
    (by positivity : 0 ≤ 8 * K) one_pos
  have hsqrt {ε : ℝ} (hε : 0 < ε) : ∀ᶠ g in 𝓝[>] (0 : ℝ), √g ≤ ε :=
    ((Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).mono_left
      nhdsWithin_le_nhds).eventually_le_const hε
  refine ⟨γs₀, ?_⟩
  filter_upwards [eventually_exists_isSlowGauge C hC P eMc O Hc hΛ c₀ hθ,
    C.eventually_stepRadius_le_sqrt_ref c₀.cf_pos.le,
    (TubeSetting.eventually_forall_ref (hsqrt (div_pos hθ hK₀))).atConstants C,
    (TubeSetting.eventually_forall_ref (hsqrt (half_pos hc.pos))).atConstants C] with
    g hgauge hrad hθ' hρ hg Z l E n hn γs c hcc D i W m V q hγs hℓ hW hm hgen hδ hV _ hq
  subst hcc
  have hKc : C.runCarriedRadiusConstant c B = K := hK.symm
  rw [hKc] at hq hgen ⊢
  rw [← hm] at hq
  have hq₀ := hC.q₀_pos.le
  have hδ' := hδ.trans (min_le_left _ _)
  have hL : 1 < L := Z.scales.one_lt_L
  have hm₁ : 1 ≤ m := (one_le_generationThreshold hL _ _).trans hgen
  have hjm : W.1.val + 1 + m ≤ Z.setting.k := hm ▸ hn
  have hj₀ := Z.setting.runBounds_stepRadius_pos Z.run.x c E ((Nat.le_add_right _ m).trans hjm)
  have hn₀ := Z.setting.runBounds_stepRadius_pos Z.run.x c E hjm
  have hrad' (j) : (Z.setting.runBounds c Z.run.x E j).stepRadius ≤ √(Z.setting.ref j) :=
    hrad hg Z.setting Z.run.x j
  -- the radii at the step `j = j_W` in those at the step `n + 1`
  have hκ := mul_le_mul_of_nonneg_left
    (Z.setting.runBounds_stepRadius_le_mul Z.run.x c E hq₀ hm₁ hjm le_rfl) hK₀.le
  have hsc (d : ℕ) : K * (Z.setting.runBounds c Z.run.x E (W.1 + 1 + m)).stepRadius *
      ((L : ℝ) ^ m)⁻¹ ^ d ≤
        carriedRadiusFactor L C.β₀ K m d * (Z.setting.runBounds c Z.run.x E (W.1 + 1)).stepRadius :=
    (mul_le_mul_of_nonneg_right hκ (by positivity)).trans_eq (by
      rw [carriedRadiusFactor, show (C.toParameterConstants g hg).β₀ = C.β₀ from rfl]; ring)
  have hR₁ : carriedRadiusFactor L C.β₀ K m 1 ≤ 1 / 20 :=
    (isLeast_generationThreshold hL _ _).1.2 m hgen
  have hR₀ : 0 ≤ carriedRadiusFactor L C.β₀ K m 1 :=
    mul_nonneg (mul_nonneg hK₀.le (carriedKappa_nonneg _ _)) (by positivity)
  have hδL : ((L : ℝ) ^ m)⁻¹ ≤ W.carriedDiameter Λ m :=
    W.inv_pow_le_carriedDiameter (one_le_two.trans hΛ) m
  have hc𝒞 : 8 * E.repConst * (K * (Z.setting.runBounds c Z.run.x E (W.1 + 1 + m)).stepRadius) ≤
      1 := by
    have hk := D.isInductiveStepSetting.k_le
    have h₁ := hγs₀ E.repConst E.repConst_nonneg _ (Z.setting.tube.ref_pos _)
      ((Z.ref_le_coupling hjm).trans (Z.isHistory.coupling_le_of_zpow_le_stoppingCouplingInvSq hjm
        (by omega) (γs₀.pos E.repConst_nonneg) hγs))
    have h₂ := mul_le_mul_of_nonneg_left (hrad' (W.1 + 1 + m))
      (mul_nonneg (by positivity : 0 ≤ 8 * K) E.repConst_nonneg)
    exact (le_of_eq (by ring)).trans (h₂.trans h₁)
  obtain ⟨v, B', ζ, hXB, hXb, hx₀, hD, hU⟩ :=
    hgauge hg Z l E n hn γs c rfl D i W m V hℓ hW hm hδ' hV
  rw [← hm] at hD hU
  refine TermGroup.hasReducedPair_of_isSlowGauge hW.2.2.1
    (fun i ↦ (D.isInductiveStepSetting.isStepLoops hn (r := Z.setting.K - l - (n + 1))
      (by have := D.isInductiveStepSetting.k_le_sub_level; omega)).exists_isPathFromTo i) hq hc
    hjm hXB hXb hx₀ hU
    ((mul_le_mul_of_nonneg_left ((hrad' _).trans (hθ' hg Z.setting _)) hK₀.le).trans_eq
      (mul_div_cancel₀ _ hK₀.ne')) hθ.le le_rfl hδ' hD
    (fun i ↦ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (E.repConst_le (List.getElem_mem _)) (by norm_num)) (by positivity)).trans hc𝒞)
    hj₀.le ((hrad' _).trans (hρ hg Z.setting _)) hR₀
    ((congrArg _ (pow_one _).symm).trans_le (hsc 1)) (hsc 2) (by linarith only [hR₁]) ?_
  -- `2 R₂ ≤ 5 R₁ δ_W`
  have hR₂ : carriedRadiusFactor L C.β₀ K m 2 =
      carriedRadiusFactor L C.β₀ K m 1 * ((L : ℝ) ^ m)⁻¹ := by
    simp only [carriedRadiusFactor]; ring
  rw [hR₂]
  have h₁ := mul_le_mul_of_nonneg_left hδL hR₀
  have h₂ := mul_nonneg hR₀ ((by positivity : 0 ≤ ((L : ℝ) ^ m)⁻¹).trans hδL)
  linarith only [h₁, h₂]

/-- The gauge and path estimates of [WL] `prop:one-carried`(ii) along the run for the
insertion of the old form, with the same stopping bound as for the common endpoint. -/
theorem eventually_hasReducedPair (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (hΛ : 2 ≤ Λ)
    (c₀ : DressedLoopConstants Λ) {ρ B : ℝ} (hc : ReductionConstants G ρ cG)
    (hB : 0 < B) (hcf : 4 * B * c₀.cF * c₀.cf ≤ 1) :
    ∃ γs₀ : StoppingCouplingBound, ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc) (l : ℕ)
      (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - l)) G) (n : ℕ)
      (hn : n + 1 ≤ Z.k) (γs : StoppingCouplingBound)
      (c : DressedRunConstants Λ C.A₁ C.p₀) (_ : c.toDressedLoopConstants = c₀)
      (D : Z.InductiveStepData Λ γs c l E n hn) (i) (W) (m : ℕ)
      (V : GField G Z.scales.size) (q : PairOn N (univ : Finset (Site Z.scales.size))),
      γs₀ E.repConst ^ (-2 : ℤ) ≤
        Z.setting.tube.stoppingCouplingInvSq (D.rg.stoppingIndex Z.gbar l) →
      D.newTerm.label.NoLargeFields → (D.oldForm i).IsDeviationSpecies W →
      W.1.val + 1 + m = n + 1 →
      generationThreshold L C.β₀ (C.runCarriedRadiusConstant c B) ≤ m →
      W.carriedDiameter Λ m ≤ carriedCutoff Z.setting.cubeSystem.M c.cF cG →
      (V, 0) ∈ D.newTerm.realPoints → (V, 0) ∈ (D.oldForm i).realConf (W.1 + 1) →
      q ∈ stepNbhd G Z.scales c.βd c.cF (n + 1)
        (C.runCarriedRadiusConstant c B * (Z.setting.runBounds c Z.run.x E (n + 1)).stepRadius)
        V.toConfig univ →
      (D.oldForm i).HasReducedPair c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
        W V (q.restrict (subset_univ _))
        (carriedRadiusFactor L C.β₀ (C.runCarriedRadiusConstant c B) m 1)
        (carriedRadiusFactor L C.β₀ (C.runCarriedRadiusConstant c B) m 2)
        (W.carriedDiameter Λ m) := by
  obtain ⟨γs₀, hred⟩ := eventually_termGroup_hasReducedPair C hC P eMc O Hc hΛ c₀ hc hB hcf
  refine ⟨γs₀, ?_⟩
  filter_upwards [hred] with g h hg Z l E n hn γs c hcc D i W m V q hγs hℓ hW hm hgen hδ hV hV' hq
  exact (h hg Z l E n hn γs c hcc D i W m V q hγs hℓ hW hm hgen hδ hV hV' hq).hasReducedPair
    (D.isEnsembleFullyDressedAt_oldForm i).isFullyDressed hW.1 hV'

end ParameterConstants.ChainRunSetting

end CoreLean.WilsonLoop
