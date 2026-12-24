module

public import CoreLean.RetainedUnitAverageHolo
public import CoreLean.RetainedUnitAverageComplex

@[expose] public section

/-!
# `lem:unit-average-bond`: the statement

BALABAN_CORE.tex (`51ed4c202745`), Lemma "The Average on the Unit Lattice at One Bond", assembled from
`RetainedUnitBondAnalysis`, `RetainedUnitBondMaps`, `RetainedUnitBondFixed`, `RetainedUnitAverageBond`, and
`RetainedUnitAverageHolo`.

The number `r_M` of `lem:average-domain` enters the lemma through `r₀ = min{(256L)⁻¹, r_M/4}` and, in (iv), through
the bound `r_M ≤ r_G/(16L)` by which the quotient `M(e^{iB}V)(c)M(V)(c)⁻¹` lies within the radius `r_G` of
`lem:logarithm`(ii); (i)–(iii) hold for every `r_M > 0`. "Holomorphic in `A` at a fixed `u`" is stated for the
configuration `V_A = (e^{iA})^{u⁻¹}`, which agrees with `V` in everything the lemma concerns: `F(V; ·) = F(V_A; ·)` and
`D̃` at `V` is `D̃` at `V_A`.
-/

open Matrix NormedSpace Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  RelativeAverage StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n] {h : ℕ} {y : Site n} {μ : Fin 4}

/-! ### The objects of the lemma depend on `V` through `F(V; ·)` only -/

section Congr

variable {V V' : Config N n} (hf : ∀ B, unitLog V B y μ h = unitLog V' B y μ h)
include hf

lemma Qt_congr : Qt V y μ h = Qt V' y μ h := by
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : (fun B => unitLog V B y μ h) = fun B => unitLog V' B y μ h := funext hf
  have h2 : ((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h = ((2 * h + 1 : ℕ) : ℂ) • Qt V' y μ h := by
    rw [LQt_gen, LQt_gen, e]
  exact smul_right_injective _ hL h2

lemma Ct_congr (X : Form1 N n) : Ct V X y μ h = Ct V' X y μ h := by
  simp only [Ct_gen, hf]

lemma qc_congr : qc V y μ h = qc V' y μ h := by
  rw [qc, qc, Qt_congr hf]

lemma iotaC_congr : iotaC V y μ h = iotaC V' y μ h := by
  rw [iotaC, iotaC, qc_congr hf]

lemma Dt_congr (a : ℝ) (B : Form1 N n) : Dt V y μ h a B = Dt V' y μ h a B := by
  simp only [Dt, iotaC_congr hf, Ct_congr hf]

end Congr

variable {G : GaugeGroup N} {rM : ℝ} {V : Config N n} {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N n}

/-- The configuration `V_A = (e^{iA})^{u⁻¹}` satisfies the hypothesis of the lemma with the same `u` and `A`. -/
lemma BondHyp.toVA (H : BondHyp G h rM y μ V u A) : BondHyp G h rM y μ (VA u A) u A :=
  ⟨H.hn, H.u_G, H.u0, H.A_lieC, H.A_small, fun ν z _ => VA_gauge u A ν z⟩

lemma BondHyp.unitLog_eq_VA (H : BondHyp G h rM y μ V u A) (B : Form1 N n) :
    unitLog V B y μ h = unitLog (VA u A) B y μ h := by
  rw [unitLog_eq_T H, unitLog_eq_T H.toVA]

/-- **`lem:unit-average-bond`**. For a closed gauge group `G` there is `r_G > 0` such that for `0 < r_M ≤ r_G/(16L)`,
every bond `c = (y, y + Le_μ)` of `T^{(n+1)}`, and every configuration `V` with `V^u = e^{iA}` on the bonds of `B¹(c)`,
`u` with values in `G` and `u(c₋) = id`, `A` with values in `𝔤^c` and `‖A‖_c ≤ r₀²/(32L³)` (`BondHyp`):

* (i) for `‖B‖_c < r₀` the matrix under the logarithm lies within `1/4` of `id`, `‖F(V; B)‖ ≤ 1`, `F(V; ·)` is
  holomorphic, and holomorphic in `A` at the fixed `u`; `q_c = L⁻⁴(I + E_c)Ad_{u(z_c)}` with `‖E_c‖ ≤ 1/4`, `Lq_c` is
  invertible with `‖(Lq_c)⁻¹‖ ≤ 2L³`, and `‖L(Q̃B)(c)‖ ≤ ‖B‖_c/r₀`;
* (ii) `eq:unit-remainder` for `‖B‖_c, ‖B'‖_c ≤ r₀/4`, and `‖C̃^{(2)}(B)(c)‖ ≤ 8‖B‖_c²/r₀²`;
* (iii) for `‖B‖_c ≤ a₇` the equation `z = C̃(B - δ_c(Lq_c)⁻¹z)(c)` has exactly one solution with `‖z‖ ≤ a₇`, namely
  `D̃(B)(c)`, and `‖D̃(B)(c)‖ ≤ C_ul‖B‖_c²`; `D̃` is holomorphic in `B`, and in `A` at the fixed `u`, and its part of
  the second order is `C̃^{(2)}`;
* (iv) `q_c` maps `𝔤^c` to itself, and `L(Q̃B)(c)`, `C̃(B)(c)`, `D̃(B)(c)` lie in `𝔤^c` for `B` with values in `𝔤^c`;
  if `A` has values in `𝔤`, the same holds with `𝔤` (core `51ed4c202745`, FINDINGS F559). -/
theorem retained_unit_average_bond [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ rG : ℝ, 0 < rG ∧ ∀ {n : ℕ} [NeZero n] {h : ℕ} {rM : ℝ} {y : Site n} {μ : Fin 4} {V : Config N n}
      {u : Site n → GLN} {A : Form1 N n}, 0 < rM → rM ≤ rG / (16 * Lr h) → BondHyp G h rM y μ V u A →
      -- (i)
      (∀ B : Form1 N n, normC y h μ B < r0 h rM →
        ‖((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 4 ∧
        ‖unitLog V B y μ h‖ ≤ 1 ∧ unitLog V B y μ h = unitLog (VA u A) B y μ h ∧
        AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => unitLog (VA u p.1) p.2 y μ h) (A, B)) ∧
      AnalyticOnNhd ℂ (fun B => unitLog V B y μ h) {B | normC y h μ B < r0 h rM} ∧
      qc V y μ h = (((Lr h ^ 4)⁻¹ : ℝ) : ℂ) • ((1 + Ec y μ h A) * AdL (u (zc y μ h))) ∧
      ‖Ec y μ h A‖ ≤ 1 / 4 ∧
      IsUnit (((2 * h + 1 : ℕ) : ℂ) • qc V y μ h) ∧
      ‖Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc V y μ h)‖ ≤ 2 * Lr h ^ 3 ∧
      (∀ B : Form1 N n, ‖((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h B‖ ≤ normC y h μ B / r0 h rM) ∧
      -- (ii)
      (∀ B B' : Form1 N n, normC y h μ B ≤ r0 h rM / 4 → normC y h μ B' ≤ r0 h rM / 4 →
        ‖Ct V B y μ h‖ ≤ 4 * normC y h μ B ^ 2 / r0 h rM ^ 2 ∧
        ‖Ct V B y μ h - Ct V B' y μ h‖ ≤
          16 / r0 h rM ^ 2 * max (normC y h μ B) (normC y h μ B') * normC y h μ (B - B')) ∧
      (∀ B : Form1 N n, ‖Ct2 V B y μ h‖ ≤ 8 * normC y h μ B ^ 2 / r0 h rM ^ 2) ∧
      -- (iii)
      (∀ B : Form1 N n, normC y h μ B ≤ a7 h rM →
        (∃! z : Mat, ‖z‖ ≤ a7 h rM ∧ Ct V (B - iotaC V y μ h z) y μ h = z) ∧
        ‖Dt V y μ h (a7 h rM) B‖ ≤ a7 h rM ∧
        Ct V (B - iotaC V y μ h (Dt V y μ h (a7 h rM) B)) y μ h = Dt V y μ h (a7 h rM) B ∧
        ‖Dt V y μ h (a7 h rM) B‖ ≤ Cul h rM * normC y h μ B ^ 2) ∧
      AnalyticOnNhd ℂ (Dt V y μ h (a7 h rM)) {B | normC y h μ B < a7 h rM} ∧
      (∀ B : Form1 N n, Dt V y μ h (a7 h rM) B = Dt (VA u A) y μ h (a7 h rM) B) ∧
      (∀ B : Form1 N n, normC y h μ B < a7 h rM →
        AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => Dt (VA u p.1) y μ h (a7 h rM) p.2) (A, B)) ∧
      (∀ B : Form1 N n, secondPart (Dt V y μ h (a7 h rM)) B = Ct2 V B y μ h) ∧
      -- (iv)
      (G.LieInput → (∀ Z : Mat, Z ∈ G.lieC → qc V y μ h Z ∈ G.lieC) ∧
        (∀ B : Form1 N n, (∀ ν z, B ν z ∈ G.lieC) → ((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h B ∈ G.lieC) ∧
        (∀ B : Form1 N n, (∀ ν z, B ν z ∈ G.lieC) → normC y h μ B < r0 h rM → Ct V B y μ h ∈ G.lieC) ∧
        (∀ B : Form1 N n, (∀ ν z, B ν z ∈ G.lieC) → normC y h μ B ≤ a7 h rM →
          Dt V y μ h (a7 h rM) B ∈ G.lieC)) ∧
      (G.LieInput → (∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie) →
        (∀ Z : Mat, Z ∈ G.lie → qc V y μ h Z ∈ G.lie) ∧
        (∀ B : Form1 N n, (∀ ν z, B ν z ∈ G.lie) → normC y h μ B < r0 h rM → Ct V B y μ h ∈ G.lie) ∧
        (∀ B : Form1 N n, (∀ ν z, B ν z ∈ G.lie) → normC y h μ B ≤ a7 h rM →
          Dt V y μ h (a7 h rM) B ∈ G.lie)) := by
  obtain ⟨r, hr, -, hW⟩ := log_mem_lie G hGc
  have hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie :=
    fun W hWG hWr => (hW W hWG r hWr le_rfl).1
  refine ⟨r, hr, fun {n} _ {h} {rM} {y} {μ} {V} {u} {A} hrM hrMG H => ?_⟩
  have hr0 := r0_pos (h := h) hrM
  have ha7 := a7_pos (h := h) hrM
  have hA0 : normC y h μ A < r0 h rM := norm_A0_lt H hrM
  refine ⟨fun B hB => ⟨matrix_bound H hrM B hB, unitLog_norm_le H hrM B hB, H.unitLog_eq_VA B,
      unitLog_VA_analyticAt H.hn H.u0 H.u_G hrM hA0 hB⟩,
    unitLog_analyticOn H hrM, qc_formula H hrM, (Ec_norm H hrM).trans (by norm_num), (q_unit H hrM).1,
    (q_unit H hrM).2, LQt_bound H hrM,
    fun B B' hB hB' => ⟨Ct_bound H hrM B (by linarith), Ct_lipschitz H hrM B B' hB hB'⟩, Ct2_bound H hrM,
    fun B hB => ⟨(fixed_exists H hrM B hB).1, (Dt_spec H hrM B hB).1, (Dt_spec H hrM B hB).2, Dt_bound H hrM B hB⟩,
    Dt_analyticOn H hrM, fun B => Dt_congr H.unitLog_eq_VA _ B, fun B hB => Dt_VA_analyticAt hrM H.toVA hB,
    Dt_secondPart H hrM, fun hG => ⟨fun Z hZ => qc_mem_lieC H hG hGc hr hLog hrM hZ,
      fun B hB => LQt_mem_lieC H hG hGc hr hLog hrM hB, fun B hB hBs => Ct_mem_lieC H hG hGc hr hLog hrM hB hBs,
      fun B hB hBs => Dt_mem_lieC H hG hGc hr hLog hrM hB hBs⟩, fun hG hA => ⟨fun Z hZ => qc_mem_lie H hG hGc hLog hrM hrMG hA hZ,
      fun B hB hBs => Ct_mem_lie H hG hGc hLog hrM hrMG hA hB hBs,
      fun B hB hBs => Dt_mem_lie H hG hGc hLog hrM hrMG hA hB hBs⟩⟩

end RetainedUnit
end CoreLean

end
