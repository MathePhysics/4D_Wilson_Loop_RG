module

public import CoreLean.RelativeAverageAnalytic
public import CoreLean.WilsonLoop.Core.MeanDomain
public import CoreLean.WilsonLoop.Core.MeanTransport
public import CoreLean.WilsonLoop.Core.StepWeights
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace
public import CoreLean.WilsonLoop.Lattice.ComplexTransport
public import CoreLean.WilsonLoop.Lattice.ConfigAnalytic
public import CoreLean.WilsonLoop.Lattice.ConfigFamily
public import CoreLean.WilsonLoop.Lattice.ConfigHol

/-!
# The gauge-fixing function is analytic on the domain of the mean

The gauge-fixing function of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:gauge-fixing-function`), `𝐆(𝖯, V) = Σ_z (1 - Re tr V(y, z)/N)` over the mean transports
`V(y, z)` (`def:group-mean`(ii)), is real analytic along every real analytic family of gauge fields
whose value at the base point lies in the domain of the mean of a radius smaller than the Core's
`ϱ_m`: there the transports of the rule `m` are the mean transports, which are holomorphic in the
configuration (Core `lem:group-mean`; upstream's `RelativeAverage.trans_analyticAt`).  The domain
of a radius `ρ < ρ'` at a configuration gives the domain of the radius `ρ'` at the nearby
configurations, so that the rule `m` is the mean near the base point.

A gauge field near `1` lies in the domain of the mean: its plaquettes are small
(`GField.plaqDev_le_of_norm_sub_one_le`) and `Scales.meanDomain_of_plaqBoundHS` applies.

## Main statements

* `CoreLean.RelativeAverage.MeanDomainAt.eventually_ofForm`: the domain of the mean of a larger
  radius holds near a configuration in the domain, in the matrix coordinates.
* `CoreLean.WilsonLoop.Scales.analyticAt_meanTrans_ofForm`: the mean transport is holomorphic in
  the matrix coordinates of the configuration on the domain of the mean of a radius `< 2^{-10}`.
* `CoreLean.WilsonLoop.GField.plaqDev_le_of_norm_sub_one_le`: a gauge field within `t ≤ 1` of `1`
  has plaquettes at most `15 t`.
* `CoreLean.WilsonLoop.Scales.meanDomain_of_norm_sub_one_le`: so it lies in the domain of the mean
  of every radius `ρ ≤ 1/2` with `√N · 6h² · 15 t ≤ ρ`.
* `CoreLean.WilsonLoop.GField.plaqDev_le_add_of_norm_sub_le`: the plaquettes of gauge fields within
  `t` of each other differ by at most `4t`;
  `CoreLean.WilsonLoop.Scales.meanDomain_move_of_plaqDev_le`: so a move by `‖B‖_∞ ≤ t` of a field
  with plaquettes at most `α` lies in the domain of the mean of every radius `ρ ≤ 1/2` with
  `√N · 6h² (α + 4t) ≤ ρ`.
* `CoreLean.WilsonLoop.TransportRule.analyticAt_gaugeFixingFunction_mean`: **the gauge-fixing
  function of the mean rule is real analytic along real analytic families of gauge fields**
  whose value at the base point lies in the domain of the mean of a radius `ρ < ϱ_m`.

## References

* Core, `eq:gauge-fixing-function`, `def:group-mean`, `lem:group-mean`, `def:transports`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The domain of the mean in the matrix coordinates -/

namespace RelativeAverage

open BlockPaths

variable {m : ℕ} [NeZero m] {U₀ : Config N m} {y : Site m} {h : ℕ} {x : Pts h} {ρ ρ' : ℝ}

/-- **The domain of the mean of a larger radius holds near a configuration in the domain** (ours,
not stated in the Core; used for the holomorphy of the mean transports in `lem:group-mean`): if
`U₀` lies in the domain of the mean of radius `ρ` at `x`, then for `ρ < ρ'` the configurations
`ofForm X` of the matrices `X` near the coordinates of `U₀` lie in the domain of radius `ρ'`, the
quotients and the relative exponents being continuous there (`hol_analyticAt`,
`expsG_analyticAt`). -/
theorem MeanDomainAt.eventually_ofForm (hU : MeanDomainAt U₀ y h x ρ) (hρ : ρ < ρ') :
    ∀ᶠ X in 𝓝 (Config.toForm U₀), MeanDomainAt (Config.ofForm X) y h x ρ' := by
  have hV := Config.analyticAt_ofForm_apply_toForm U₀
  have hlog : ∀ i, ‖((holG (Config.ofForm (Config.toForm U₀)) y h x (enumG h x i) *
      (holG (Config.ofForm (Config.toForm U₀)) y h x (firstG h x))⁻¹ : GLN) : Mat) - 1‖ < 1 := by
    rw [Config.ofForm_toForm]
    exact hU.norm_quotG_sub_one_lt
  have hE := (expsG_analyticAt Config.ofForm hV y h x hlog).continuousAt
  refine eventually_all.2 fun i ↦ ?_
  have hq : ContinuousAt (fun X ↦ ((quotG (Config.ofForm X) y h x i : GLN) : Mat))
      (Config.toForm U₀) := by
    simp only [quotG, Units.val_mul]
    exact ((hol_analyticAt Config.ofForm hV _).fun_mul
      (inv_analyticAt (hol_analyticAt Config.ofForm hV _))).continuousAt
  have hEi : ContinuousAt (fun X ↦ expsG (Config.ofForm X) y h x i) (Config.toForm U₀) :=
    (continuous_apply i).continuousAt.comp hE
  have h₁ : ‖((quotG (Config.ofForm (Config.toForm U₀)) y h x i : GLN) : Mat) - 1‖ < 1 := by
    rw [Config.ofForm_toForm]
    exact hU.norm_quotG_sub_one_lt i
  have h₂ : ‖expsG (Config.ofForm (Config.toForm U₀)) y h x i‖ < 2 * ρ' := by
    rw [Config.ofForm_toForm]
    exact (hU.norm_expsG_le i).trans_lt (by linarith)
  filter_upwards [(hq.sub continuousAt_const).norm.eventually (gt_mem_nhds h₁),
    hEi.norm.eventually (gt_mem_nhds h₂)] with X hX₁ hX₂
  exact ⟨hX₁, hX₂.le⟩

end RelativeAverage

namespace WilsonLoop

open RelativeAverage

/-! ### The mean transport is holomorphic on the domain of the mean -/

namespace Scales

variable {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **The mean transport is holomorphic in the configuration on the domain of the mean** (Core,
`lem:group-mean`): at a configuration `U₀` in the domain of the mean of a radius `ρ < 2^{-10}` at
`z`, `X ↦ 𝐔(y, z)` formed with `ofForm X` is holomorphic at the coordinates of `U₀`
(upstream's `RelativeAverage.trans_analyticAt`). -/
theorem analyticAt_meanTrans_ofForm {ρ : ℝ} (hρ : ρ < 1 / 1024) {U₀ : Config N (S.cellNum n)}
    {z : Site (S.cellNum n)} (hU : S.MeanDomain hn ρ U₀ z) :
    AnalyticAt ℂ (fun X ↦ ((S.meanTrans hn (Config.ofForm X) z : GLN) : Mat))
      (Config.toForm U₀) := by
  have hU' : S.MeanDomain hn ρ (Config.ofForm (Config.toForm U₀)) z := by
    rwa [Config.ofForm_toForm]
  refine trans_analyticAt Config.ofForm (Config.analyticAt_ofForm_apply_toForm U₀) _ _ _
    (fun i ↦ (hU' i).1) ((pi_norm_lt_iff (by norm_num)).2 fun i ↦ ?_)
  exact ((hU' i).2).trans_lt (by linarith)

end Scales

/-! ### Gauge fields near `1` lie in the domain of the mean -/

section NearOne

variable {G : GaugeGroup N} {m : ℕ}

/-- **The plaquettes of a gauge field near `1`** (Core, `def:group`): if the values of a gauge
field on the positive bonds lie within `t ≤ 1` of `1` in the operator norm, so do their inverses
(they are unitary), the transport around a plaquette lies within `(1 + t)^4 - 1 ≤ 15 t` of `1`
(`Config.norm_hol_sub_one_le_pow`), and the plaquette is at most `15 t` in the Hilbert–Schmidt
norm. -/
theorem GField.plaqDev_le_of_norm_sub_one_le [NeZero N] {V : GField G m} {t : ℝ}
    (hV : ∀ μ x, ‖((V μ x : GLN) : Mat) - 1‖ ≤ t) (ht : t ≤ 1) (p : Site m × Fin 4 × Fin 4) :
    (plaqDev V p : ℝ) ≤ 15 * t := by
  have ht₀ : 0 ≤ t := (norm_nonneg _).trans (hV 0 0)
  have hinv (μ x) : ‖(((V.toConfig μ x)⁻¹ : GLN) : Mat) - 1‖ ≤ t := by
    rw [GField.toConfig,
      RelativeAverage.coe_inv_eq_star_of_mem_unitaryGroup (G.unitary _ (V μ x).2), ← star_one,
      ← star_sub, norm_star]
    exact hV μ x
  have h := Config.norm_hol_sub_one_le_pow (U := V.toConfig) (S := fun _ ↦ True) (t := t)
    (fun σ w _ _ ↦ ⟨hV σ w, hinv σ w⟩) (γ := plaqPath p.2.1 p.2.2 p.1)
    fun _ _ ↦ ⟨trivial, trivial⟩
  rw [coe_plaqDev]
  refine (hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _).trans (h.trans ?_)
  have h4 : (plaqPath p.2.1 p.2.2 p.1).length = 4 := rfl
  have e : (1 + t) ^ 4 - 1 = t * (4 + 6 * t + 4 * t ^ 2 + t ^ 3) := by ring
  rw [h4, e]
  have h2 := pow_le_one₀ ht₀ ht (n := 2)
  have h3 := pow_le_one₀ ht₀ ht (n := 3)
  nlinarith

/-- **The values of nearby gauge fields on the bonds**: if the values of two gauge fields on the
positive bonds lie within `t` of each other, so do their values on all bonds, the inverses of the
unitary values being their adjoints. -/
theorem GField.norm_val_sub_val_le {V V' : GField G m} {t : ℝ}
    (h : ∀ μ x, ‖((V' μ x : GLN) : Mat) - ((V μ x : GLN) : Mat)‖ ≤ t) (b : Bond m) :
    ‖((V'.toConfig.val b : GLN) : Mat) - ((V.toConfig.val b : GLN) : Mat)‖ ≤ t := by
  obtain ⟨x, ν, s⟩ := b
  cases s
  · simp only [Config.val, Bool.false_eq_true, ↓reduceIte, GField.toConfig]
    rw [RelativeAverage.coe_inv_eq_star_of_mem_unitaryGroup (G.unitary _ (V' ν _).2),
      RelativeAverage.coe_inv_eq_star_of_mem_unitaryGroup (G.unitary _ (V ν _).2), ← star_sub,
      norm_star]
    exact h ν _
  · simpa only [Config.val, ↓reduceIte, GField.toConfig] using h ν x

/-- **The plaquettes of two gauge fields** (Core, `def:group`): `|V(∂p) - 1|` is at most
`|R(∂p) - 1|` plus the operator norm of `V(∂p) - R(∂p)`, by the triangle inequality and the bound of
the Hilbert–Schmidt norm by the operator norm (`hs_le_opNorm`). -/
theorem GField.plaqDev_le_add_norm_plaq_sub [NeZero N] (V R : GField G m)
    (p : Site m × Fin 4 × Fin 4) :
    (plaqDev V p : ℝ) ≤ plaqDev R p + ‖((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) -
      ((plaq R.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat)‖ := by
  rw [coe_plaqDev, coe_plaqDev]
  calc hs (((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1)
      = hs ((((plaq R.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1) +
          (((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) -
            ((plaq R.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat))) := by
        congr 1
        abel
    _ ≤ _ := (hs_add_le _ _).trans
        (add_le_add le_rfl (hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _))

/-- **The plaquettes of nearby gauge fields** (Core, `def:group`): if the values of two gauge
fields on the positive bonds lie within `t` of each other in the operator norm, their plaquettes,
products of four unitary values, lie within `4t` of each other
(`Config.norm_hol_sub_hol_le`), so that `|V'(∂p) - 1| ≤ |V(∂p) - 1| + 4t`. -/
theorem GField.plaqDev_le_add_of_norm_sub_le [NeZero N] {V V' : GField G m} {t : ℝ}
    (h : ∀ μ x, ‖((V' μ x : GLN) : Mat) - ((V μ x : GLN) : Mat)‖ ≤ t)
    (p : Site m × Fin 4 × Fin 4) : (plaqDev V' p : ℝ) ≤ plaqDev V p + 4 * t := by
  have hone (W : GField G m) (b : Bond m) : ‖((W.toConfig.val b : GLN) : Mat)‖ ≤ 1 :=
    (CStarRing.norm_of_mem_unitary (G.unitary _ (W.val_mem b))).le
  have hhol := Config.norm_hol_sub_hol_le (γ := plaqPath p.2.1 p.2.2 p.1) (fun b _ ↦ hone V b)
    (fun b _ ↦ hone V' b) fun b _ ↦ GField.norm_val_sub_val_le h b
  have h4 : (plaqPath p.2.1 p.2.2 p.1).length = 4 := rfl
  rw [h4, Nat.cast_ofNat] at hhol
  exact (GField.plaqDev_le_add_norm_plaq_sub V' V p).trans (add_le_add le_rfl hhol)

/-- **A move by `e^{iB}` displaces the values of a gauge field by at most the size of the move**:
`‖e^{iB(μ, x)} V(μ, x) - V(μ, x)‖ ≤ ‖e^{iB(μ, x)} - 1‖ ≤ ‖B(μ, x)‖`, the values of `V` being
unitary (`LieSpace.norm_expChart_sub_one_le`); `GField.norm_move_mul_inv_sub_one_le` is the same
bound for the quotient. -/
theorem GField.norm_coe_move_apply_sub_le [NeZero N] (hG : G.LieInput) (V : GField G m)
    (B : Fin 4 → Site m → Mat) (hB : ∀ μ x, B μ x ∈ G.lie) (μ : Fin 4) (x : Site m) :
    ‖((V.move B hB μ x : GLN) : Mat) - ((V μ x : GLN) : Mat)‖ ≤ ‖B μ x‖ := by
  rw [GField.coe_move_apply, Units.val_mul, ← sub_one_mul]
  have h := GaugeGroup.LieSpace.norm_expChart_sub_one_le (hG := hG)
    (GaugeGroup.LieSpace.mk (B μ x) (hB μ x))
  rw [GaugeGroup.LieSpace.coe_expChart, GaugeGroup.LieSpace.val_mk] at h
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (CStarRing.norm_of_mem_unitary (G.unitary _ (V μ x).2)).le).trans h)

end NearOne

namespace Scales

variable {G : GaugeGroup N} {S : Scales} {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **A gauge field near `1` lies in the domain of the mean** (Core, `lem:group-mean`, the clause
on `G`): if the values of a gauge field of `T^{(n)}` lie within `t ≤ 1` of `1`, its plaquettes are
at most `15 t` (`GField.plaqDev_le_of_norm_sub_one_le`), so that it lies in the domain of the mean
of every radius `ρ ≤ 1/2` with `√N · 6h² · 15 t ≤ ρ`, `h = (L - 1)/2`, at every point
(`Scales.meanDomain_of_plaqBoundHS`). -/
theorem meanDomain_of_norm_sub_one_le [NeZero N] {V : GField G (S.cellNum n)} {t ρ : ℝ}
    (hV : ∀ μ x, ‖((V μ x : GLN) : Mat) - 1‖ ≤ t) (ht : t ≤ 1)
    (hρ : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (15 * t)) ≤ ρ) (hρ₂ : ρ ≤ 1 / 2)
    (z : Site (S.cellNum n)) : S.MeanDomain hn ρ V.toConfig z := by
  have ht₀ : 0 ≤ t := (norm_nonneg _).trans (hV 0 0)
  refine S.meanDomain_of_plaqBoundHS hn (GField.isGaugeField_toConfig _)
    (S.plaqBoundHS_regB_blockCentre_of_plaqDev_le hn (W := Finset.univ) (Finset.subset_univ _)
      fun p _ ↦ GField.plaqDev_le_of_norm_sub_one_le hV ht p) (by positivity) hρ hρ₂

/-- **A small move of `1` lies in the domain of the mean** (Core, `lem:group-mean`, the clause on
`G`): for a form `B` with values in `𝔤` and `‖B‖_∞ ≤ t ≤ 1`, the values of `e^{iB}` lie within `t`
of `1` (`LieSpace.norm_expChart_sub_one_le`), so that `e^{iB}` lies in the domain of the mean of
every radius `ρ ≤ 1/2` with `√N · 6h² · 15 t ≤ ρ` (`meanDomain_of_norm_sub_one_le`). -/
theorem meanDomain_move_one_of_norm_le [NeZero N] (hG : G.LieInput) {B : Form1 N (S.cellNum n)}
    (hB : ∀ μ x, B μ x ∈ G.lie) {t ρ : ℝ} (hBt : ‖B‖ ≤ t) (ht : t ≤ 1)
    (hρ : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (15 * t)) ≤ ρ) (hρ₂ : ρ ≤ 1 / 2)
    (z : Site (S.cellNum n)) :
    S.MeanDomain hn ρ (GField.move (1 : GField G (S.cellNum n)) B hB).toConfig z := by
  refine S.meanDomain_of_norm_sub_one_le hn (fun μ x ↦ ?_) ht hρ hρ₂ z
  simpa using (GField.norm_coe_move_apply_sub_le hG 1 B hB μ x).trans
    (((norm_le_pi_norm (B μ) x).trans (norm_le_pi_norm B μ)).trans hBt)

/-- **A small move of a gauge field with small plaquettes lies in the domain of the mean** (Core,
the proof of `lem:moved-transports`(iii), `lem:group-mean`, the clause on `G`): if the plaquettes
of a gauge field `V` of `T^{(n)}` are at most `α ≥ 0` and the form `B` with values in `𝔤` has
`‖B‖_∞ ≤ t`, the values of `e^{iB}V` lie within `t` of those of `V`
(`LieSpace.norm_expChart_sub_one_le`), its plaquettes are at most `α + 4t`
(`GField.plaqDev_le_add_of_norm_sub_le`), and it lies in the domain of the mean of every radius
`ρ ≤ 1/2` with `√N · 6h² (α + 4t) ≤ ρ` (`meanDomain_of_plaqBoundHS`). -/
theorem meanDomain_move_of_plaqDev_le [NeZero N] (hG : G.LieInput) {V : GField G (S.cellNum n)}
    {α : ℝ} (hα : 0 ≤ α) (hV : ∀ p, (plaqDev V p : ℝ) ≤ α) {B : Form1 N (S.cellNum n)}
    (hB : ∀ μ x, B μ x ∈ G.lie) {t ρ : ℝ} (hBt : ‖B‖ ≤ t)
    (hρ : Real.sqrt N * (6 * (((S.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (α + 4 * t)) ≤ ρ) (hρ₂ : ρ ≤ 1 / 2)
    (z : Site (S.cellNum n)) : S.MeanDomain hn ρ (GField.move V B hB).toConfig z := by
  have ht : 0 ≤ t := (norm_nonneg _).trans hBt
  have hmove μ x := (GField.norm_coe_move_apply_sub_le hG V B hB μ x).trans
    (((norm_le_pi_norm (B μ) x).trans (norm_le_pi_norm B μ)).trans hBt)
  refine S.meanDomain_of_plaqBoundHS hn (GField.isGaugeField_toConfig _)
    (S.plaqBoundHS_regB_blockCentre_of_plaqDev_le hn (W := Finset.univ) (Finset.subset_univ _)
      fun p _ ↦ (GField.plaqDev_le_add_of_norm_sub_le hmove p).trans
        (add_le_add (hV p) le_rfl)) (by positivity) hρ hρ₂
end Scales

/-! ### The gauge-fixing function along analytic families -/

namespace TransportRule

variable {G : GaugeGroup N} {S : Scales} {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
  {n : ℕ} (hn : n + 1 ≤ S.k) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- **The mean rule is the mean transport near a field in the domain of a smaller radius**: along a
family of gauge fields continuous at `p₀` in the matrix coordinates, whose value at `p₀` lies in
the domain of the mean of a radius `ρ < ϱ_m` at `z`, the transport of the rule `m` at `z` is the
mean transport `𝐔(y, z)` near `p₀` (`MeanDomainAt.eventually_ofForm`,
`mean_transport_of_meanDomain`). -/
theorem eventually_mean_transport_eq_meanTrans {W : E → GField G (S.cellNum n)} {p₀ : E}
    (hW : ContinuousAt (fun p ↦ Config.toForm (W p).toConfig) p₀) {ρ : ℝ}
    (hρ : ρ < GaugeGroup.meanRadiusOf r) {z : Site (S.cellNum n)}
    (hD : S.MeanDomain hn ρ (W p₀).toConfig z) :
    ∀ᶠ p in 𝓝 p₀, ((mean S hr hG).transport n hn (W p) z : GLN) =
      S.meanTrans hn (W p).toConfig z := by
  filter_upwards [hW.eventually (MeanDomainAt.eventually_ofForm hD hρ)] with p hp
  rw [Config.ofForm_toForm] at hp
  exact mean_transport_of_meanDomain hr hG hn hp

/-- **The gauge-fixing function of the mean rule is real analytic along analytic families** (Core,
`eq:gauge-fixing-function`, `lem:group-mean`): along a real analytic family of gauge fields of
`T^{(n)}` whose value at `p₀` lies in the domain of the mean of a radius `ρ < ϱ_m` at the points of
`𝖯` off the centres, `p ↦ 𝐆(𝖯, W(p))` is real analytic at `p₀`.  Near `p₀` each transport of the
rule is the mean transport (`eventually_mean_transport_eq_meanTrans`), holomorphic in the matrix
coordinates (`Scales.analyticAt_meanTrans_ofForm`), hence real analytic along the family
(`Config.analyticAt_comp_of_analyticAt_ofForm`). -/
theorem analyticAt_gaugeFixingFunction_mean (P : Finset (S.cells (n + 1) hn).Idx)
    {W : E → GField G (S.cellNum n)} {p₀ : E} (hW : GField.AnalyticFamilyAt W p₀) {ρ : ℝ}
    (hρ : ρ < GaugeGroup.meanRadiusOf r)
    (hD : ∀ z ∈ S.offCentrePoints n hn P, S.MeanDomain hn ρ (W p₀).toConfig z) :
    AnalyticAt ℝ (fun p ↦ (mean S hr hG).gaugeFixingFunction n hn P (W p)) p₀ := by
  unfold gaugeFixingFunction
  refine Finset.analyticAt_fun_sum _ fun z hz ↦ ?_
  have hc := (Config.analyticAt_toForm_comp hW).continuousAt
  have hF : AnalyticAt ℝ (fun p ↦ ntr ((S.meanTrans hn (W p).toConfig z : GLN) : Mat)) p₀ := by
    refine Config.analyticAt_comp_of_analyticAt_ofForm (F := fun U ↦ ntr ((S.meanTrans hn U z :
      GLN) : Mat)) ?_ hW
    simp only [← ntrL_apply]
    exact (ntrL.analyticAt _).comp (S.analyticAt_meanTrans_ofForm hn
      (hρ.trans_le (GaugeGroup.meanRadiusOf_le_inv_1024 r)) (hD z hz))
  have hG' : AnalyticAt ℝ (fun p ↦ 1 - (ntr ((S.meanTrans hn (W p).toConfig z : GLN) :
      Mat)).re) p₀ := analyticAt_const.sub ((Complex.reCLM.analyticAt _).comp hF)
  refine hG'.congr ?_
  filter_upwards [eventually_mean_transport_eq_meanTrans hr hG hn hc hρ (hD z hz)] with p hp
  simp only [hp]

end TransportRule

end WilsonLoop

end CoreLean
