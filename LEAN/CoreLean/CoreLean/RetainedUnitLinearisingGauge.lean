module

public import CoreLean.RetainedUnitLinearising
public import CoreLean.AxialBox
public import CoreLean.Psi
public import CoreLean.RetainedAxialSmallness

@[expose] public section

/-!
# `prop:unit-linearising`(iv): a gauge at a bond, and the configurations near a gauge field

BALABAN_CORE.tex (`51ed4c202745`), the first two statements of `prop:unit-linearising`(iv).

* `unit_axial_gauge`: if the plaquettes of a gauge field `V` with corners in `B¹(c)` are at most `α`, with
  `3√N L α ≤ r_G`, then the axial transports `u_c(z) = V(τ_z)` from `c₋` (`axialU`) have values in `G`, `u_c(c₋) = id`,
  `V^{u_c} = e^{iA}` on the bonds of `B¹(c)` with `A ∈ 𝔤` and `‖A(b)‖ ≤ (π/2)√N(3L)α`, and `u_c(z_c) = V(γ_c)`
  (`lem:axial-box` with `y₀ = c₋`, `m = 3L`).
* `unit_bondHyp_of_plaquettes`: with `224√N L⁴α ≤ r₀²` this is the hypothesis of `lem:unit-average-bond` at `c`.
* `unit_perturbed_bondHyp`: if moreover the plaquettes are at most `α/2`, every configuration `𝐕` with
  `𝐕(b) = e^{iY(b)}V(b)` on the bonds of `B¹(c)`, `Y(b) ∈ 𝔤^c`, `‖Y(b)‖ ≤ r₀²/(128L³)`, satisfies the hypothesis with
  the same `u_c` (the statement as repaired in FINDINGS F558).
-/

open Matrix NormedSpace Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  RelativeAverage StraightExtension MultiscaleAverages AxialBox

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n] {h : ℕ}

/-! ### The box `B¹(c)` in offsets -/

lemma inBox_rep {y z : Site n} {μ : Fin 4} (hz : InBc y h μ z) :
    LatticePaths.InBox (loB h) (hiB h μ) (rep y h z) :=
  hz.elim (fun hm => inBox_M hm) (fun hp => inBox_P hp)

lemma rep_add_unit (hn : 4 * h + 3 ≤ n) {y z : Site n} {μ ν : Fin 4} (hz : InBc y h μ z) :
    rep y h (z + unit n ν) = rep y h z + Pi.single ν 1 := by
  funext σ
  by_cases hσ : σ = ν
  · subst hσ
    simp only [Pi.add_apply, Pi.single_eq_same]
    have hb : -(h : ℤ) ≤ rep y h z σ ∧ rep y h z σ ≤ 3 * h + 1 := by
      by_cases hσμ : σ = μ
      · subst hσμ; exact inBc_rep_eq hz
      · obtain ⟨b1, b2⟩ := inBc_rep_ne hz hσμ; exact ⟨b1, by linarith⟩
    have hn' : (4 * h + 3 : ℤ) ≤ n := by exact_mod_cast hn
    refine (rep_unique y h (a := rep y h z σ + 1) (by linarith [hb.1]) (by linarith [hb.2]) ?_).symm
    push_cast
    rw [rep_cast]
    simp only [unit, Pi.add_apply, Pi.single_eq_same]
    ring
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero]
    exact rep_add_unit_ne y h hσ

lemma sum_natAbs_box_le {μ : Fin 4} {v : Fin 4 → ℤ} (hv : LatticePaths.InBox (loB h) (hiB h μ) v) :
    ((Finset.univ.sum fun σ => (v σ).natAbs : ℕ) : ℝ) ≤ 3 * Lr h := by
  have hb : ∀ σ, (v σ).natAbs ≤ if σ = μ then 3 * h + 1 else h := fun σ => by
    have := hv σ
    simp only [loB, hiB] at this
    have hz : ((v σ).natAbs : ℤ) ≤ (if σ = μ then 3 * h + 1 else h : ℕ) := by
      rw [Int.natCast_natAbs, abs_le]
      split_ifs at this ⊢ with hσ <;> push_cast <;> constructor <;> linarith [this.1, this.2]
    exact_mod_cast hz
  have hs : (Finset.univ.sum fun σ => (v σ).natAbs) ≤ 6 * h + 1 := by
    refine (Finset.sum_le_sum fun σ _ => hb σ).trans ?_
    fin_cases μ <;> simp [Fin.sum_univ_four] <;> omega
  have : ((Finset.univ.sum fun σ => (v σ).natAbs : ℕ) : ℝ) ≤ ((6 * h + 1 : ℕ) : ℝ) := by exact_mod_cast hs
  refine this.trans ?_
  simp only [Lr]; push_cast; linarith

/-! ### The axial gauge at a bond -/

/-- **The axial transports from `c₋`**: `u_c(z) = V(τ_z)`, `τ_z` running through the coordinates `0, 1, 2, 3`. -/
def axialU (V : Config N n) (y : Site n) (h : ℕ) : Site n → GLN :=
  fun z => V.hol (stair y (rep y h z) [0, 1, 2, 3] 0)

/-- **`prop:unit-linearising`(iv), a gauge** (`lem:axial-box` at `y₀ = c₋`, `m = 3L`). -/
theorem unit_axial_gauge (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ rA : ℝ, 0 < rA ∧ ∀ {n : ℕ} [NeZero n] {h : ℕ} (V : Config N n), IsGField G V → ∀ (y : Site n) (μ : Fin 4)
      (α : ℝ), 4 * h + 4 ≤ n → 0 ≤ α →
      (∀ μ' ν x, PlaqIn {z | InBc y h μ z} μ' ν x → hs (((plaq V μ' ν x : GLN) : Mat) - 1) ≤ α) →
      Real.sqrt N * (3 * Lr h) * α ≤ rA →
      ∃ A : Form1 N n,
        (∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie ∧ ‖A ν z‖ ≤ Real.pi / 2 * (Real.sqrt N * (3 * Lr h) * α) ∧
          (V.gauge (axialU V y h)) ν z = expU (Complex.I • A ν z)) ∧
        (∀ z, InBc y h μ z → axialU V y h z ∈ G.carrier) ∧ axialU V y h y = 1 ∧
        axialU V y h (zc y μ h) = V.hol (segZ μ y h) := by
  obtain ⟨rA, hrA, hax⟩ := axial_box G hGc
  refine ⟨rA, hrA, fun {n} _ {h} V hV y μ α hn hα hP hr => ?_⟩

  have h0 : LatticePaths.InBox (loB h) (hiB h μ) 0 := fun σ => by
    simp only [loB, hiB, Pi.zero_apply]; split_ifs <;> constructor <;> omega
  have hm : ∀ v, LatticePaths.InBox (loB h) (hiB h μ) v →
      ((Finset.univ.sum fun σ => (v σ).natAbs : ℕ) : ℝ) ≤ 3 * Lr h := fun v hv => sum_natAbs_box_le hv
  have hP' : ∀ μ' ν x, PlaqIn (boxR y (loB h) (hiB h μ)) μ' ν x → hs (((plaq V μ' ν x : GLN) : Mat) - 1) ≤ α :=
    fun μ' ν x hx => hP μ' ν x ⟨RetainedAxialSmallness.twoBlocks_endpoints hn hx.1,
      RetainedAxialSmallness.twoBlocks_endpoints hn hx.2.1, RetainedAxialSmallness.twoBlocks_endpoints hn hx.2.2.1,
      RetainedAxialSmallness.twoBlocks_endpoints hn hx.2.2.2⟩
  obtain ⟨h1, h2, h3, h4⟩ := hax V hV y (loB h) (hiB h μ) h0 (3 * Lr h) α hm hα hP' hr
  choose! Af hAf using h3
  refine ⟨fun ν z => Af (rep y h z) ν, fun ν z hb => ?_, fun z hz => h1 _ (inBox_rep hz), ?_, ?_⟩
  · have hv := inBox_rep hb.1
    have he := rep_add_unit (ν := ν) (by omega) hb.1
    have hv' : LatticePaths.InBox (loB h) (hiB h μ) (rep y h z + Pi.single ν 1) := he ▸ inBox_rep hb.2
    obtain ⟨hA1, hA2, hA3⟩ := hAf (rep y h z) ν hv hv'
    refine ⟨hA1, hA3, ?_⟩
    rw [← hA2]
    simp only [Config.gauge, axialU, he]
    congr 2
    simp only [Config.val, if_true, StraightExtension.ofs_rep]
  · have hr0 : rep y h y = 0 := by
      have := rep_ofs (n := n) y h (v := 0) fun σ => by simp only [Pi.zero_apply]; constructor <;> omega
      rwa [show ofs y (0 : Fin 4 → ℤ) = y by funext σ; simp [ofs]] at this
    simp only [axialU, hr0]
    exact h2
  · have hrz : rep y h (zc y μ h) = Pi.single μ (h : ℤ) := by
      refine rep_ofs y h fun σ => ?_
      by_cases hσ : σ = μ
      · subst hσ; simp only [Pi.single_eq_same]; constructor <;> omega
      · simp only [Pi.single_eq_of_ne hσ]; constructor <;> omega
    simp only [axialU, hrz]
    rw [h4 _ μ fun σ hσ => Pi.single_eq_of_ne hσ _, Pi.single_eq_same]

/-- With `224√N L⁴α ≤ r₀²` the gauge of `unit_axial_gauge` is the hypothesis of `lem:unit-average-bond` at `c`:
`‖A‖_c ≤ (3π/2)√N Lα ≤ 7√N Lα ≤ r₀²/(32L³)`. -/
theorem unit_bondHyp_of_plaquettes {G : GaugeGroup N} {rM : ℝ} {V : Config N n} {y : Site n} {μ : Fin 4}
    {α : ℝ} {A : Form1 N n} (hn : 4 * h + 2 ≤ n) (hα : 0 ≤ α)
    (hα' : 224 * Real.sqrt N * Lr h ^ 4 * α ≤ r0 h rM ^ 2)
    (hA : ∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie ∧ ‖A ν z‖ ≤ Real.pi / 2 * (Real.sqrt N * (3 * Lr h) * α) ∧
      (V.gauge (axialU V y h)) ν z = expU (Complex.I • A ν z))
    (hu : ∀ z, InBc y h μ z → axialU V y h z ∈ G.carrier) (hu0 : axialU V y h y = 1) :
    BondHyp G h rM y μ V (axialU V y h) A := by
  have hL := Lr_pos h
  have hb : Real.pi / 2 * (Real.sqrt N * (3 * Lr h) * α) ≤ r0 h rM ^ 2 / (32 * Lr h ^ 3) := by
    rw [le_div_iff₀ (by positivity)]
    have hπ := Real.pi_lt_four
    have h0 : 0 ≤ Real.sqrt N * α := by positivity
    have e : Real.pi / 2 * (Real.sqrt N * (3 * Lr h) * α) * (32 * Lr h ^ 3) =
        Real.pi * 48 * (Real.sqrt N * Lr h ^ 4 * α) := by ring
    rw [e]
    have h1 : 0 ≤ Real.sqrt N * Lr h ^ 4 * α := by positivity
    nlinarith
  refine ⟨hn, hu, hu0, fun ν z hb' => GaugeGroup.lie_subset_lieC (hA ν z hb').1, ?_, fun ν z hb' => (hA ν z hb').2.2⟩
  have hb0 : 0 ≤ r0 h rM ^ 2 / (32 * Lr h ^ 3) := by positivity
  refine (pi_norm_le_iff_of_nonneg hb0).2 fun ν => (pi_norm_le_iff_of_nonneg hb0).2 fun z => ?_
  by_cases hbz : BondBc y h μ ν z
  · rw [restrictC_of_bond hbz]; exact (hA ν z hbz).2.1.trans hb
  · rw [restrictC_of_not_bond hbz, norm_zero]; exact hb0

/-! ### The configurations near a gauge field -/

/-- `‖Ψ(X, Y)‖ ≤ ‖X‖ + ‖Y‖ + 256‖X‖‖Y‖` for `‖X‖, ‖Y‖ ≤ 1/32` (`eq:product-lipschitz` at `(0, 0)`). -/
lemma norm_psi_le_sum {X Y : Mat} (hX : ‖X‖ ≤ 1 / 32) (hY : ‖Y‖ ≤ 1 / 32) :
    ‖psi X Y‖ ≤ ‖X‖ + ‖Y‖ + 256 * (‖X‖ * ‖Y‖) := by
  have h0 : psi (0 : Mat) 0 = 0 := psi_zero_right (by rw [norm_zero]; norm_num)
  have h := psi_lipschitz (X := 0) (Y := 0) (by rw [norm_zero]; norm_num) (by rw [norm_zero]; norm_num) hX hY
  rw [h0, norm_zero, zero_mul, add_zero, sub_zero, sub_zero, sub_zero] at h
  have h2 : ‖psi X Y‖ ≤ ‖psi X Y - X - Y‖ + ‖X‖ + ‖Y‖ := by
    calc ‖psi X Y‖ = ‖(psi X Y - X - Y) + X + Y‖ := by abel_nf
      _ ≤ ‖(psi X Y - X - Y) + X‖ + ‖Y‖ := norm_add_le _ _
      _ ≤ _ := by linarith [norm_add_le (psi X Y - X - Y) X]
  nlinarith [norm_nonneg X, norm_nonneg Y]

/-- `(e^{iY}V)^u(b) = e^{iΨ(Ad_{u(b₋)}Y, A)}` if `V^u(b) = e^{iA}`. -/
lemma gauge_perturb {u : Site n → GLN} {V W : Config N n} {ν : Fin 4} {z : Site n} {Y A : Mat}
    (hW : W ν z = expU (Complex.I • Y) * V ν z) (hV : (V.gauge u) ν z = expU (Complex.I • A))
    (hs : ‖Ad (u z) Y‖ + ‖A‖ < Real.log 2) :
    (W.gauge u) ν z = expU (Complex.I • psi (Ad (u z) Y) A) := by
  have e1 : (W.gauge u) ν z = (u z * expU (Complex.I • Y) * (u z)⁻¹) * ((V.gauge u) ν z) := by
    rw [show (W.gauge u) ν z = u z * W ν z * (u (z + unit n ν))⁻¹ from rfl,
      show (V.gauge u) ν z = u z * V ν z * (u (z + unit n ν))⁻¹ from rfl, hW]
    simp only [mul_assoc, inv_mul_cancel_left]
  rw [e1, hV, expU_conj, Ad_smul]
  ext1
  simp only [Units.val_mul, expU_val]
  rw [exp_I_psi hs]

/-- `‖Ψ(X, A)‖ ≤ 2s` for `‖X‖ ≤ s/2`, `‖A‖ ≤ s`, `s ≤ 2⁻¹⁴`. -/
lemma psi_small_bound {X A : Mat} {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2 ^ 14) (hX : ‖X‖ ≤ s / 2)
    (hA : ‖A‖ ≤ s) : ‖psi X A‖ ≤ 2 * s := by
  have hs32 : s ≤ 1 / 32 := hs1.trans (by norm_num)
  have h1 := norm_psi_le_sum (X := X) (Y := A) (by linarith) (by linarith)
  have hp : ‖X‖ * ‖A‖ ≤ s / 2 * s := mul_le_mul hX hA (norm_nonneg _) (by linarith)
  have h5 : s * s ≤ s * (1 / 2 ^ 14) := mul_le_mul_of_nonneg_left hs1 hs0
  have hq : 256 * (‖X‖ * ‖A‖) ≤ s / 2 := by nlinarith
  linarith

/-- The bound of a form on `B¹(c)` from bounds at its bonds. -/
lemma normC_le_of_bonds {y : Site n} {μ : Fin 4} {Y : Form1 N n} {b : ℝ} (hb0 : 0 ≤ b)
    (hY : ∀ ν z, BondBc y h μ ν z → ‖Y ν z‖ ≤ b) : normC y h μ Y ≤ b := by
  refine (pi_norm_le_iff_of_nonneg hb0).2 fun ν => (pi_norm_le_iff_of_nonneg hb0).2 fun z => ?_
  by_cases hbz : BondBc y h μ ν z
  · rw [restrictC_of_bond hbz]; exact hY ν z hbz
  · rw [restrictC_of_not_bond hbz, norm_zero]; exact hb0

/-- The perturbed form at the bonds of `B¹(c)`, with an abstract size `s ≤ 2⁻¹⁴`. -/
lemma perturb_form {G : GaugeGroup N} (hG : G.LieInput) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2 ^ 14)
    {V W : Config N n} {y : Site n} {μ : Fin 4} {u : Site n → GLN} {A : Form1 N n}
    (hu : ∀ z, InBc y h μ z → u z ∈ G.carrier)
    (hA : ∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie ∧ ‖A ν z‖ ≤ s ∧ (V.gauge u) ν z = expU (Complex.I • A ν z))
    (hW : ∀ ν z, BondBc y h μ ν z → ∃ Y ∈ G.lieC, ‖Y‖ ≤ s / 2 ∧ W ν z = expU (Complex.I • Y) * V ν z) :
    ∃ Ψ : Form1 N n, ∀ ν z, BondBc y h μ ν z → Ψ ν z ∈ G.lieC ∧ ‖Ψ ν z‖ ≤ 2 * s ∧
      (W.gauge u) ν z = expU (Complex.I • Ψ ν z) := by
  choose! Yf hYf using hW
  refine ⟨fun ν z => psi (Ad (u z) (Yf ν z)) (A ν z), fun ν z hb => ?_⟩
  obtain ⟨hY1, hY2, hY3⟩ := hYf ν z hb
  obtain ⟨hA1, hA2, hA3⟩ := hA ν z hb
  have hX : ‖Ad (u z) (Yf ν z)‖ ≤ s / 2 := (GaugeGroup.opNorm_Ad (hu z hb.1) _).trans_le hY2
  have h14 : s ≤ 1 / 32 := hs1.trans (by norm_num)
  have hsum : ‖Ad (u z) (Yf ν z)‖ + ‖A ν z‖ < 1 / 10 := by linarith
  have hlog : ‖Ad (u z) (Yf ν z)‖ + ‖A ν z‖ < Real.log 2 := hsum.trans (by
    have := log_two_gt_eighth; linarith)
  exact ⟨psi_mem hG (CoreLean.GaugeGroup.Ad_mem_lieC_of_mem (hu z hb.1) hY1) (GaugeGroup.lie_subset_lieC hA1) hsum,
    psi_small_bound hs0 hs1 hX hA2, gauge_perturb hY3 hA3 hlog⟩

lemma s_small {h : ℕ} {rM : ℝ} (hrM : 0 < rM) : r0 h rM ^ 2 / (64 * Lr h ^ 3) ≤ 1 / 2 ^ 14 := by
  have hr := r0_pos (h := h) hrM
  have hL := Lr_ge_one h
  have hr0 : r0 h rM ≤ 1 / 256 :=
    calc r0 h rM = 1 * r0 h rM := (one_mul _).symm
      _ ≤ Lr h * r0 h rM := mul_le_mul_of_nonneg_right hL hr.le
      _ ≤ 1 / 256 := Lr_mul_r0 h rM
  have hL3 : 1 ≤ Lr h ^ 3 := one_le_pow₀ hL
  have h1 : r0 h rM ^ 2 / (64 * Lr h ^ 3) ≤ r0 h rM ^ 2 / 64 :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
  have h2 : r0 h rM ^ 2 ≤ (1 / 256) ^ 2 := pow_le_pow_left₀ hr.le hr0 2
  have h3 : r0 h rM ^ 2 / 64 ≤ (1 / 256) ^ 2 / 64 := div_le_div_of_nonneg_right h2 (by norm_num)
  have h4 : ((1 : ℝ) / 256) ^ 2 / 64 ≤ 1 / 2 ^ 14 := by norm_num
  linarith

/-- **`prop:unit-linearising`(iv), the configurations near a gauge field** (the repaired statement, FINDINGS F558):
if `V^{u} = e^{iA}` on the bonds of `B¹(c)` with `A ∈ 𝔤`, `‖A(b)‖ ≤ r₀²/(64L³)`, `u` with values in `G` and
`u(c₋) = id`, then every `𝐕` with `𝐕(b) = e^{iY(b)}V(b)`, `Y(b) ∈ 𝔤^c`, `‖Y(b)‖ ≤ r₀²/(128L³)` on these bonds
satisfies the hypothesis of `lem:unit-average-bond` at `c` with the same `u`. -/
theorem unit_perturbed_bondHyp {G : GaugeGroup N} (hG : G.LieInput) {rM : ℝ} (hrM : 0 < rM) {V : Config N n}
    {y : Site n} {μ : Fin 4} {u : Site n → GLN} {A : Form1 N n} (hn : 4 * h + 2 ≤ n)
    (hu : ∀ z, InBc y h μ z → u z ∈ G.carrier) (hu0 : u y = 1)
    (hA : ∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie ∧ ‖A ν z‖ ≤ r0 h rM ^ 2 / (64 * Lr h ^ 3) ∧
      (V.gauge u) ν z = expU (Complex.I • A ν z))
    (W : Config N n) (hW : ∀ ν z, BondBc y h μ ν z → ∃ Y ∈ G.lieC, ‖Y‖ ≤ r0 h rM ^ 2 / (128 * Lr h ^ 3) ∧
      W ν z = expU (Complex.I • Y) * V ν z) :
    ∃ Ψ : Form1 N n, BondHyp G h rM y μ W u Ψ := by
  have hr := r0_pos (h := h) hrM
  have hL := Lr_pos h
  have hhalf : r0 h rM ^ 2 / (128 * Lr h ^ 3) = r0 h rM ^ 2 / (64 * Lr h ^ 3) / 2 := by field_simp; ring
  have htwo : 2 * (r0 h rM ^ 2 / (64 * Lr h ^ 3)) = r0 h rM ^ 2 / (32 * Lr h ^ 3) := by field_simp; ring
  rw [hhalf] at hW
  obtain ⟨Ψ, hΨ⟩ := perturb_form hG (by positivity) (s_small hrM) hu hA hW
  rw [htwo] at hΨ
  exact ⟨Ψ, hn, hu, hu0, fun ν z hb => (hΨ ν z hb).1,
    normC_le_of_bonds (by positivity) fun ν z hb => (hΨ ν z hb).2.1, fun ν z hb => (hΨ ν z hb).2.2⟩

end RetainedUnit
end CoreLean

end
