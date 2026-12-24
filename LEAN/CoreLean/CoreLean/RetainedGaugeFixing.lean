module

public import CoreLean.RetainedUnitDecouple
public import CoreLean.GaugeFixing
public import CoreLean.WilsonLoop.Lattice
public import CoreLean.RelativeAverageCov
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Units
public import CoreLean.HaarCompact

@[expose] public section

/-!
# `def:gauge-fixing`, `lem:gauge-fixing`: the insertion of the gauge fixing

BALABAN_CORE.tex (`950cc689bbc5`). Plan: `SECTION10_PLAN.md`, A3, sub-steps (G1)–(G4).

* (G1) `compactSpace_carrier`: a closed gauge group is compact (its matrices are unitary, hence bounded, and
  `Units.val` is inducing).
* (G3) `gaugeZ`, `gaugeG`, `chiAx`: `z(g, ε)`, `𝐆(𝖯, V_n)`, `χ_Ax(𝖯, V_n)` of `def:gauge-fixing`, with the transports
  `V_n(y, x) = trans V_n (Ly) h x` of `def:group-mean`(ii) and the points of `𝖯'` indexed by the pairs `(y, x)`,
  `y ∈ 𝖯`, `x ∈ B¹(y) \ {y}`.
* (G4) `ofs_up_inj` (the blocks of distinct points of `T^{(n+1)}` are disjoint), `extGauge` (a function on `𝖯'` as a
  gauge transformation of `T^{(n)}`, `id` elsewhere), and `retained_gauge_fixing` (`eq:gauge-fixing-identity`).
-/

open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AxialReference MultiscaleAverages RelativeAverage BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### (G1) Compactness -/

/-- **(G1)** A gauge group whose matrices form a closed set is compact. -/
theorem compactSpace_carrier (G : GaugeGroup N) (hGc : IsClosed G.mats) : CompactSpace G.carrier := by
  have hb : Bornology.IsBounded G.mats := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : Mat)).2 ⟨‖(1 : Mat)‖, fun M hM => ?_⟩
    obtain ⟨U, hU, rfl⟩ := hM
    rw [Metric.mem_closedBall, dist_zero_right]
    have := opNorm_unitary_mul ((U : GLN) : Mat) 1 1 (G.unitary U hU) (Submonoid.one_mem _)
    rw [mul_one, mul_one] at this
    rw [this]
  have hc : IsCompact G.mats := Metric.isCompact_of_isClosed_isBounded hGc hb
  have himg : (Units.val '' (G.carrier : Set GLN)) = G.mats := by
    ext M
    simp only [Set.mem_image, SetLike.mem_coe, GaugeGroup.mats, Set.mem_setOf_eq]
  have hcar : IsCompact (G.carrier : Set GLN) := by
    rw [Units.isOpenEmbedding_val.isInducing.isCompact_iff, himg]; exact hc
  exact isCompact_iff_compactSpace.1 hcar

/-! ### (G3) The gauge-fixing function -/

variable {h m k n : ℕ}

/-- The points `x ∈ B¹(y) \ {y}` of the blocks of the points `y ∈ 𝖯`, as pairs. -/
abbrev PairsP (P : Finset (Site (nn h m k (n + 1)))) := {p : P × Pts h // offP h p.2 ≠ 0}

/-- The transport `V_n(y, x)` of `def:group-mean`(ii) at the pair `(y, x)`. -/
def transP (V : Config N (nn h m k n)) {P : Finset (Site (nn h m k (n + 1)))} (p : PairsP (h := h) (m := m) (k := k)
    (n := n) P) : GLN :=
  trans V (up h m k n p.1.1) h p.1.2

/-- **`def:gauge-fixing`**: `𝐆(𝖯, V_n) = Σ_{y ∈ 𝖯} Σ_{x ∈ B¹(y) \ {y}} (1 - re tr V_n(y, x))`. -/
def gaugeG (P : Finset (Site (nn h m k (n + 1)))) (V : Config N (nn h m k n)) : ℝ :=
  ∑ p : PairsP (h := h) (m := m) (k := k) (n := n) P, (1 - (ntr ((transP V p : GLN) : Mat)).re)

open Classical in
/-- **`def:gauge-fixing`**: `χ_Ax(𝖯, V_n) = Π_{y ∈ 𝖯} Π_{x ∈ B¹(y) \ {y}} χ(‖V_n(y, x) - id‖ < ε)`. -/
def chiAx (P : Finset (Site (nn h m k (n + 1)))) (V : Config N (nn h m k n)) (ε : ℝ) : ℝ :=
  ∏ p : PairsP (h := h) (m := m) (k := k) (n := n) P,
    if ‖((transP V p : GLN) : Mat) - 1‖ < ε then 1 else 0

/-- **`eq:gauge-normalisation`**: `z(g, ε) = ∫_G χ(‖v - id‖ < ε) e^{-(1 - re tr v)/g²} dv`. -/
def gaugeZ (G : GaugeGroup N) [CompactSpace G.carrier] (g ε : ℝ) : ℝ :=
  GaugeFixing.z (WilsonLoop.haar G) (fun v : G.carrier => ‖((v : GLN) : Mat) - 1‖)
    (fun v : G.carrier => (ntr ((v : GLN) : Mat)).re) g ε

/-! ### (G4) The insertion -/

/-- The blocks of distinct points of `T^{(n+1)}` are disjoint: `Ly + d = Ly' + d'` with `d, d' ∈ [-h, h]⁴` forces
`y = y'` and `d = d'`. -/
theorem ofs_up_inj (hn : n < k) {y y' : Site (nn h m k (n + 1))} {d d' : Fin 4 → ℤ} (hd : InM h d)
    (hd' : InM h d') (e : ofs (MultiscaleAverages.up h m k n y) d = ofs (MultiscaleAverages.up h m k n y') d') :
    y = y' ∧ d = d' := by
  have key : ∀ σ, d σ = d' σ ∧ ∃ t : ℤ, ((y σ).val : ℤ) - (y' σ).val = (nn h m k (n + 1) : ℤ) * t := by
    intro σ
    have eσ := congrFun e σ
    simp only [ofs, Pi.add_apply, MultiscaleAverages.up] at eσ
    have hc : (((2 * (h : ℤ) + 1) * ((y σ).val : ℤ) + d σ : ℤ) : ZMod (nn h m k n)) =
        (((2 * (h : ℤ) + 1) * ((y' σ).val : ℤ) + d' σ : ℤ) : ZMod (nn h m k n)) := by
      push_cast; push_cast at eσ; exact eσ
    obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hc
    rw [nn_succ h m k n hn] at ht
    push_cast at ht
    have hs : (2 * (h : ℤ) + 1) * (((y σ).val : ℤ) - (y' σ).val + (nn h m k (n + 1) : ℤ) * t) = d' σ - d σ := by
      linear_combination -ht
    have h0 := mul_L_eq_zero (h := h) (s := ((y σ).val : ℤ) - (y' σ).val + (nn h m k (n + 1) : ℤ) * t)
      (by rw [hs]; linarith [(hd σ).1, (hd σ).2, (hd' σ).1, (hd' σ).2])
      (by rw [hs]; linarith [(hd σ).1, (hd σ).2, (hd' σ).1, (hd' σ).2])
    rw [h0, mul_zero] at hs
    exact ⟨by linarith, -t, by linarith⟩
  refine ⟨funext fun σ => ?_, funext fun σ => (key σ).1⟩
  obtain ⟨t, ht⟩ := (key σ).2
  exact val_sub_eq_zero ht

open Classical in
/-- A function on the points of `𝖯'` as a gauge transformation of `T^{(n)}`, `id` at the other sites. -/
def extGauge {P : Finset (Site (nn h m k (n + 1)))} (w : PairsP (h := h) (m := m) (k := k) (n := n) P → GLN) :
    Site (nn h m k n) → GLN := fun z =>
  if hz : ∃ p : PairsP (h := h) (m := m) (k := k) (n := n) P,
      ofs (MultiscaleAverages.up h m k n p.1.1) (offP h p.1.2) = z then w (Classical.choose hz) else 1

lemma inM_zero' : InM h (0 : Fin 4 → ℤ) := fun σ => by simp

lemma extGauge_center (hn : n < k) {P : Finset (Site (nn h m k (n + 1)))}
    (w : PairsP (h := h) (m := m) (k := k) (n := n) P → GLN) (y : Site (nn h m k (n + 1))) :
    extGauge w (MultiscaleAverages.up h m k n y) = 1 := by
  unfold extGauge
  rw [dif_neg]
  rintro ⟨p, hp⟩
  have e : ofs (MultiscaleAverages.up h m k n p.1.1) (offP h p.1.2) = ofs (MultiscaleAverages.up h m k n y) 0 := by
    rw [hp, ofs_zero]
  exact p.2 (ofs_up_inj hn (offP_inM h _) inM_zero' e).2

lemma extGauge_pair (hn : n < k) {P : Finset (Site (nn h m k (n + 1)))}
    (w : PairsP (h := h) (m := m) (k := k) (n := n) P → GLN) (p : PairsP (h := h) (m := m) (k := k) (n := n) P) :
    extGauge w (ofs (MultiscaleAverages.up h m k n p.1.1) (offP h p.1.2)) = w p := by
  unfold extGauge
  have hz : ∃ q : PairsP (h := h) (m := m) (k := k) (n := n) P,
      ofs (MultiscaleAverages.up h m k n q.1.1) (offP h q.1.2) =
        ofs (MultiscaleAverages.up h m k n p.1.1) (offP h p.1.2) := ⟨p, rfl⟩
  rw [dif_pos hz]
  congr 1
  obtain ⟨hy, hx⟩ := ofs_up_inj hn (offP_inM h _) (offP_inM h _) (Classical.choose_spec hz)
  exact Subtype.ext (Prod.ext (Subtype.ext hy) (offP_inj h hx))

lemma card_pairsP (P : Finset (Site (nn h m k (n + 1)))) :
    Fintype.card (PairsP (h := h) (m := m) (k := k) (n := n) P) = ((2 * h + 1) ^ 4 - 1) * P.card := by
  classical
  have e : PairsP (h := h) (m := m) (k := k) (n := n) P ≃ P × {x : Pts h // offP h x ≠ 0} :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩)
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe, mul_comm]
  congr 1
  have hc : Fintype.card {x : Pts h // offP h x = 0} = 1 := by
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨fun _ => ⟨h, by omega⟩, by funext σ; simp [offP]⟩, fun x => Subtype.ext (offP_inj h ?_)⟩
    rw [x.2]; funext σ; simp [offP]
  rw [Fintype.card_subtype_compl, hc, card_pts]

/-- `V^u(y, x) = V(y, x)u(x)⁻¹` for `u = extGauge w`, by `trans_gauge` with `u(Ly) = id`. -/
lemma transP_extGauge (hn : n < k) {P : Finset (Site (nn h m k (n + 1)))} (V : Config N (nn h m k n))
    (hY : ∀ y ∈ P, ∀ x i, ‖expsG V (MultiscaleAverages.up h m k n y) h x i‖ ≤ 1 / 1024)
    (w : PairsP (h := h) (m := m) (k := k) (n := n) P → GLN) (p : PairsP (h := h) (m := m) (k := k) (n := n) P) :
    transP (V.gauge (extGauge w)) p = transP V p * (w p)⁻¹ := by
  unfold transP
  rw [trans_gauge V _ _ h _ (fun X => by rw [extGauge_center hn, Ad_one]; linarith [norm_nonneg X])
    (hY p.1.1 p.1.1.2 p.1.2), extGauge_center hn, extGauge_pair hn, one_mul]

/-- The integrand in the form of `GaugeFixing.gauge_fixing`. -/
lemma gaugeFixing_integrand (hn : n < k) {G : GaugeGroup N} {P : Finset (Site (nn h m k (n + 1)))}
    (V : Config N (nn h m k n))
    (hY : ∀ y ∈ P, ∀ x i, ‖expsG V (MultiscaleAverages.up h m k n y) h x i‖ ≤ 1 / 1024)
    (hVG : ∀ p : PairsP (h := h) (m := m) (k := k) (n := n) P, transP V p ∈ G.carrier) (g ε : ℝ)
    (w : PairsP (h := h) (m := m) (k := k) (n := n) P → G.carrier) :
    chiAx P (V.gauge (extGauge fun p => (w p : GLN))) ε *
        Real.exp (-(1 / g ^ 2) * gaugeG P (V.gauge (extGauge fun p => (w p : GLN)))) =
      (∏ x, Set.indicator {v : G.carrier | ‖((v : GLN) : Mat) - 1‖ < ε} (fun _ => (1 : ℝ))
          ((⟨transP V x, hVG x⟩ : G.carrier) * (w x)⁻¹)) *
        Real.exp (-(1 / g ^ 2) * ∑ x, (1 - (ntr
          ((((⟨transP V x, hVG x⟩ : G.carrier) * (w x)⁻¹ : G.carrier) : GLN) : Mat)).re)) := by
  have hprod : ∀ x, (if ‖((transP (V.gauge (extGauge fun p => (w p : GLN))) x : GLN) : Mat) - 1‖ < ε then (1 : ℝ)
      else 0) = Set.indicator {v : G.carrier | ‖((v : GLN) : Mat) - 1‖ < ε} (fun _ => (1 : ℝ))
        ((⟨transP V x, hVG x⟩ : G.carrier) * (w x)⁻¹) := fun x => by
    rw [transP_extGauge hn V hY, Set.indicator_apply]
    rfl
  have hsum : ∀ x, (1 - (ntr ((transP (V.gauge (extGauge fun p => (w p : GLN))) x : GLN) : Mat)).re) =
      (1 - (ntr ((((⟨transP V x, hVG x⟩ : G.carrier) * (w x)⁻¹ : G.carrier) : GLN) : Mat)).re) :=
    fun x => by rw [transP_extGauge hn V hY]; rfl
  unfold chiAx gaugeG
  rw [Finset.prod_congr rfl fun x _ => hprod x, Finset.sum_congr rfl fun x _ => hsum x]

/-- **`lem:gauge-fixing`** (`eq:gauge-fixing-identity`). For a finite set `𝖯` of points of `T^{(n+1)}` and a field
`V_n` on `T^{(n)}` whose transports `V_n(y, x)`, `y ∈ 𝖯`, lie in `G` and are defined (`‖expsG‖ ≤ 1/1024`), the
integral over the gauge transformations `u` of the points of `𝖯'`, `id` elsewhere, with the normalised Haar measure,
of `χ_Ax(𝖯, V_n^u) exp(-𝐆(𝖯, V_n^u)/g²)` is `z(g, ε)^{(L⁴ - 1)#𝖯}`. -/
theorem retained_gauge_fixing [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hn : n < k)
    (P : Finset (Site (nn h m k (n + 1)))) (V : Config N (nn h m k n))
    (hY : ∀ y ∈ P, ∀ x i, ‖expsG V (MultiscaleAverages.up h m k n y) h x i‖ ≤ 1 / 1024)
    (hVG : ∀ p : PairsP (h := h) (m := m) (k := k) (n := n) P, transP V p ∈ G.carrier) (g ε : ℝ) :
    haveI := compactSpace_carrier G hGc
    ∫ w : PairsP (h := h) (m := m) (k := k) (n := n) P → G.carrier,
        chiAx P (V.gauge (extGauge fun p => (w p : GLN))) ε *
          Real.exp (-(1 / g ^ 2) * gaugeG P (V.gauge (extGauge fun p => (w p : GLN))))
        ∂(Measure.pi fun _ => WilsonLoop.haar G) =
      gaugeZ G g ε ^ (((2 * h + 1) ^ 4 - 1) * P.card) := by
  haveI := compactSpace_carrier G hGc
  haveI : (WilsonLoop.haar G).IsHaarMeasure := by unfold WilsonLoop.haar; infer_instance
  haveI : IsFiniteMeasure (WilsonLoop.haar G) := by unfold WilsonLoop.haar; infer_instance
  rw [integral_congr_ae (Filter.Eventually.of_forall (gaugeFixing_integrand hn V hY hVG g ε)),
    GaugeFixing.gauge_fixing (WilsonLoop.haar G) (fun v : G.carrier => ‖((v : GLN) : Mat) - 1‖)
      (fun v : G.carrier => (ntr ((v : GLN) : Mat)).re) g ε (fun x => ⟨transP V x, hVG x⟩), card_pairsP]
  rfl

end RetainedUnit
end CoreLean

end
