import CoreLean.WalkLocalDomains
import CoreLean.LieCChart

/-! # The openness of the local domains among the `𝔤^c`-valued quadruples

BALABAN_CORE.tex, `lem:local-units`(i) (l. 10037): "for a fixed gauge field the conditions on `A''` are finitely many
strict inequalities between continuous functions … so `𝔔_u(□)` is open". The smallness `QSmall` is witnessed by a
decomposition `e^{ia₀A'}U = e^{iB}U₀` on the bonds of `□̃^m`; for `v'` near `v` with values in `𝔤^c` the configuration
`e^{ia₀A'_{v'}}U = (e^{ia₀A'_{v'}}e^{-ia₀A'_v})e^{iB}U₀ = e^{iB'}U₀` with `B' = Ψ(Z, B)`, `e^{iZ} = e^{ia₀A'_{v'}}e^{-ia₀A'_v}`
(`exp_perturb`), `‖B' - B‖ ≤ 2‖Z‖`, and the bounds of `SmallWith` hold with `α₁ + κ`, `κ = (c - α - α₁)/2`
(`bond_perturb`, `qSmall_open`). -/

open scoped Matrix.Norms.L2Operator
open NormedSpace Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N}

/-- **One bond**: if `e^{iX}W = e^{iB}U₀` with `X, B ∈ 𝔤^c`, `‖B‖ ≤ 1/256`, then for `ε ∈ 𝔤^c` with `‖ε‖ ≤ 1` and
`z = 10e^{2(‖X‖+1)}‖ε‖ ≤ 1/256`, `e^{i(X+ε)}W = e^{iB'}U₀` with `B' ∈ 𝔤^c`, `‖B' - B‖ ≤ 2z`. -/
lemma bond_perturb (hG : G.LieInput) {X B ε : Mat} (hX : X ∈ G.lieC) (hB : B ∈ G.lieC) (hε : ε ∈ G.lieC)
    (hB256 : ‖B‖ ≤ 1 / 256) (hε1 : ‖ε‖ ≤ 1) (hz : 10 * Real.exp (2 * (‖X‖ + 1)) * ‖ε‖ ≤ 1 / 256)
    {W U0 : GLN} (hW : expU (Complex.I • X) * W = expU (Complex.I • B) * U0) :
    ∃ B' ∈ G.lieC, ‖B' - B‖ ≤ 2 * (10 * Real.exp (2 * (‖X‖ + 1)) * ‖ε‖) ∧
      expU (Complex.I • (X + ε)) * W = expU (Complex.I • B') * U0 := by
  obtain ⟨Z, hZl, hZn, hZe⟩ := exp_perturb hG hX hε hε1 hz
  have hZ32 : ‖Z‖ ≤ 1 / 32 := hZn.trans (hz.trans (by norm_num))
  refine ⟨psi Z B, psi_mem hG hZl hB (by linarith), ?_, ?_⟩
  · have h0 : ‖(0 : Mat)‖ ≤ 1 / 32 := by rw [norm_zero]; norm_num
    have hB32 : ‖B‖ ≤ 1 / 32 := hB256.trans (by norm_num)
    have h := psi_lipschitz h0 hB32 hZ32 hB32
    rw [psi_zero_left (by linarith), sub_self, sub_zero, norm_zero, mul_zero, add_zero, sub_zero] at h
    have h1 : ‖psi Z B - B‖ ≤ ‖psi Z B - B - Z‖ + ‖Z‖ := by
      have := norm_add_le (psi Z B - B - Z) Z
      rwa [sub_add_cancel] at this
    have h2 : 256 * (‖B‖ * ‖Z‖) ≤ ‖Z‖ := by
      have := mul_le_mul_of_nonneg_right hB256 (norm_nonneg Z)
      nlinarith
    linarith
  · have hZu : expU (Complex.I • (X + ε)) * (expU (Complex.I • X))⁻¹ = expU (Complex.I • Z) := by
      ext1
      rw [Units.val_mul, expU_val, expU_inv, expU_val, expU_val, ← hZe, smul_neg]
    have hPu : expU (Complex.I • Z) * expU (Complex.I • B) = expU (Complex.I • psi Z B) := by
      ext1
      rw [Units.val_mul, expU_val, expU_val, expU_val, exp_I_psi (by linarith [log_two_gt_eighth])]
    calc expU (Complex.I • (X + ε)) * W
        = expU (Complex.I • (X + ε)) * (expU (Complex.I • X))⁻¹ * (expU (Complex.I • X) * W) := by group
      _ = expU (Complex.I • Z) * (expU (Complex.I • B) * U0) := by rw [hZu, hW]
      _ = expU (Complex.I • psi Z B) * U0 := by rw [← mul_assoc, hPu]

/-- `‖Ad_gd‖ ≤ ‖g‖‖g⁻¹‖‖d‖`. -/
lemma norm_Ad_le' (g : GLN) (d : Mat) : ‖Ad g d‖ ≤ ‖(g : Mat)‖ * ‖((g⁻¹ : GLN) : Mat)‖ * ‖d‖ := by
  unfold Ad
  calc ‖(g : Mat) * d * ((g⁻¹ : GLN) : Mat)‖ ≤ ‖(g : Mat) * d‖ * ‖((g⁻¹ : GLN) : Mat)‖ := norm_mul_le _ _
    _ ≤ ‖(g : Mat)‖ * ‖d‖ * ‖((g⁻¹ : GLN) : Mat)‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = _ := by ring

open Classical in
/-- **`QSmall` is open among the `𝔤^c`-valued quadruples**, at every gauge field, for `c ≤ 1/256`. -/
theorem qSmall_open (hG : G.LieInput) {c : ℝ} (hc : c ≤ 1 / 256) (m : ℕ) (q : Cube S hM hR)
    (U : Config N (SequenceAverages.N0 S))
    {v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)} (hv : LieCQuad G v) (hmem : Quad.move U v ∈ QSmall G c m q) :
    ∀ᶠ v' in nhds v, LieCQuad G v' → Quad.move U v' ∈ QSmall G c m q := by
  obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB, A, w, hw, hA, hBl, hgauge, hval, hdiff⟩ := hmem
  have hLj1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have ha0 : 0 < SequenceAverages.a0 S := SequenceAverages.a0_pos S
  set KX : ℝ := Real.exp (2 * (SequenceAverages.a0 S * ‖v.1‖ + 1)) with hKX
  have hKX : 0 < KX := Real.exp_pos _
  set CU : ℝ := ∑ μ : Fin 4, ∑ x : Site (SequenceAverages.N0 S),
    ‖((U0 μ x : GLN) : Mat)‖ * ‖(((U0 μ x)⁻¹ : GLN) : Mat)‖ with hCU
  have hCU0 : 0 ≤ CU := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  have hCUle : ∀ μ x, ‖((U0 μ x : GLN) : Mat)‖ * ‖(((U0 μ x)⁻¹ : GLN) : Mat)‖ ≤ CU := fun μ x =>
    (Finset.single_le_sum (f := fun x => ‖((U0 μ x : GLN) : Mat)‖ * ‖(((U0 μ x)⁻¹ : GLN) : Mat)‖)
      (fun _ _ => by positivity) (Finset.mem_univ x)).trans
    (Finset.single_le_sum (f := fun μ => ∑ x, ‖((U0 μ x : GLN) : Mat)‖ * ‖(((U0 μ x)⁻¹ : GLN) : Mat)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ μ))
  set κ : ℝ := (c - α - α₁) / 2 with hκ
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  set Lj : ℝ := (S.L : ℝ) ^ (q.1 : ℕ) with hLj
  set D : ℝ := 2 * Lj + Lj ^ 2 * (2 * CU + 2) with hD
  have hD0 : 0 < D := by positivity
  set zmax : ℝ := min (1 / 256) (κ / D) with hzmax
  have hz0 : 0 < zmax := lt_min (by norm_num) (div_pos hκ0 hD0)
  have hDz : D * zmax ≤ κ := by
    have := min_le_right (1 / 256) (κ / D)
    rw [← hzmax, le_div_iff₀ hD0] at this
    linarith
  set δ : ℝ := min (1 / SequenceAverages.a0 S) (zmax / (10 * KX * SequenceAverages.a0 S)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ0, fun {v'} hv' hv'l => ?_⟩
  rw [dist_eq_norm] at hv'
  -- the per-bond perturbation
  have hbond : ∀ μ x, x ∈ enl q m → x + unit _ μ ∈ enl q m → ∃ B' ∈ G.lieC, ‖B' - B μ x‖ ≤ 2 * zmax ∧
      expU (Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1) μ x)) * U μ x =
        expU (Complex.I • B') * U0 μ x := by
    intro μ x hx hx'
    set X : Mat := ((SequenceAverages.a0 S : ℝ) : ℂ) • v.1 μ x with hXd
    set ε : Mat := ((SequenceAverages.a0 S : ℝ) : ℂ) • (v'.1 μ x - v.1 μ x) with hεd
    have hXl : X ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).smul_mem _ (hv.1 μ x)
    have hεl : ε ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).smul_mem _
      ((GaugeGroup.lieCSubmodule hG).sub_mem (hv'l.1 μ x) (hv.1 μ x))
    have hnorm : ∀ Y : Mat, ‖((SequenceAverages.a0 S : ℝ) : ℂ) • Y‖ = SequenceAverages.a0 S * ‖Y‖ := fun Y => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]
    have hdiffn : ‖v'.1 μ x - v.1 μ x‖ ≤ ‖v' - v‖ :=
      (norm_le_pi_norm (v'.1 μ - v.1 μ) x).trans ((norm_le_pi_norm (v'.1 - v.1) μ).trans (norm_fst_le (v' - v)))
    have hεn : ‖ε‖ ≤ SequenceAverages.a0 S * ‖v' - v‖ := by
      rw [hεd, hnorm]; exact mul_le_mul_of_nonneg_left hdiffn ha0.le
    have hXn : ‖X‖ ≤ SequenceAverages.a0 S * ‖v.1‖ := by
      rw [hXd, hnorm]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (v.1 μ) x).trans (norm_le_pi_norm v.1 μ)) ha0.le
    have hδ1 : SequenceAverages.a0 S * ‖v' - v‖ ≤ 1 := by
      have := mul_lt_mul_of_pos_left (hv'.trans_le (min_le_left _ _)) ha0
      rw [mul_one_div_cancel ha0.ne'] at this
      exact this.le
    have hKXle : Real.exp (2 * (‖X‖ + 1)) ≤ KX := Real.exp_le_exp.2 (by linarith)
    have hzb : 10 * Real.exp (2 * (‖X‖ + 1)) * ‖ε‖ ≤ zmax := by
      have h1 : SequenceAverages.a0 S * ‖v' - v‖ ≤ zmax / (10 * KX) := by
        have := mul_lt_mul_of_pos_left (hv'.trans_le (min_le_right _ _)) ha0
        have e : SequenceAverages.a0 S * (zmax / (10 * KX * SequenceAverages.a0 S)) = zmax / (10 * KX) := by
          field_simp
        rw [e] at this; exact this.le
      have h2 : 10 * KX * (SequenceAverages.a0 S * ‖v' - v‖) ≤ zmax := by
        rw [le_div_iff₀ (by positivity)] at h1; linarith
      calc 10 * Real.exp (2 * (‖X‖ + 1)) * ‖ε‖ ≤ 10 * KX * (SequenceAverages.a0 S * ‖v' - v‖) := by
            gcongr
        _ ≤ zmax := h2
    have hB256 : ‖B μ x‖ ≤ 1 / 256 := by
      have h1 := (hval μ x hx hx').2
      have : ‖B μ x‖ ≤ (S.L : ℝ) ^ (q.1 : ℕ) * ‖B μ x‖ := le_mul_of_one_le_left (norm_nonneg _) hLj1
      linarith
    obtain ⟨B', hB'l, hB'n, hB'e⟩ := bond_perturb hG hXl (hBl μ x) hεl hB256 (hεn.trans hδ1)
      (hzb.trans (min_le_left _ _)) (W := U μ x) (U0 := U0 μ x) (hUB μ x hx hx')
    refine ⟨B', hB'l, hB'n.trans (by linarith), ?_⟩
    have e : X + ε = (((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1) μ x := by
      rw [hXd, hεd, ← smul_add, add_sub_cancel]; rfl
    rw [← e]; exact hB'e
  choose! Bf hBfl hBfn hBfe using hbond
  set B' : Form1 N (SequenceAverages.N0 S) := fun μ x =>
    if x ∈ enl q m ∧ x + unit _ μ ∈ enl q m then Bf μ x else B μ x with hB'
  have hB'Q : ∀ μ x, x ∈ enl q m → x + unit _ μ ∈ enl q m → B' μ x = Bf μ x := fun μ x hx hx' => by
    simp only [hB', if_pos (And.intro hx hx')]
  have hd : ∀ μ x, x ∈ enl q m → x + unit _ μ ∈ enl q m → ‖B' μ x - B μ x‖ ≤ 2 * zmax := fun μ x hx hx' => by
    rw [hB'Q μ x hx hx']; exact hBfn μ x hx hx'
  have hup : ∀ μ x, x ∈ enl q m → x + unit _ μ ∈ enl q m → ‖B' μ x‖ ≤ ‖B μ x‖ + 2 * zmax := fun μ x hx hx' => by
    have := norm_add_le (B' μ x - B μ x) (B μ x)
    rw [sub_add_cancel] at this
    linarith [hd μ x hx hx']
  refine ⟨α, α₁ + κ, hα, by linarith, by rw [hκ]; linarith, U0, B', fun μ x hx hx' => ?_, A, w, hw, hA,
    fun μ x => ?_, hgauge, fun μ x hx hx' => ⟨(hval μ x hx hx').1, ?_⟩,
    fun μ μ' ν x h1 h2 h3 h4 h5 => ⟨(hdiff μ μ' ν x h1 h2 h3 h4 h5).1, ?_⟩⟩
  · show expU (Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1) μ x)) * U μ x =
      expU (Complex.I • B' μ x) * U0 μ x
    rw [hB'Q μ x hx hx']; exact hBfe μ x hx hx'
  · show B' μ x ∈ G.lieC
    simp only [hB']
    split_ifs with h
    · exact hBfl μ x h.1 h.2
    · exact hBl μ x
  · have e1 := mul_le_mul_of_nonneg_left (hup μ x hx hx') (by positivity : (0 : ℝ) ≤ Lj)
    have h0 := (hval μ x hx hx').2
    have hDexp : D * zmax = 2 * Lj * zmax + Lj ^ 2 * (2 * CU * zmax) + Lj ^ 2 * (2 * zmax) := by rw [hD]; ring
    have hLz : 0 ≤ Lj ^ 2 * (2 * CU * zmax) + Lj ^ 2 * (2 * zmax) := by positivity
    linarith
  · have hdd := (hdiff μ μ' ν x h1 h2 h3 h4 h5).2
    set g : GLN := U0 μ' x with hg
    have hsplit : Ad g (B' ν (x + unit _ μ')) - B' ν x = (Ad g (B ν (x + unit _ μ')) - B ν x) +
        Ad g (B' ν (x + unit _ μ') - B ν (x + unit _ μ')) - (B' ν x - B ν x) := by
      rw [Ad_sub]; abel
    have hAdd : ‖Ad g (B' ν (x + unit _ μ') - B ν (x + unit _ μ'))‖ ≤ CU * (2 * zmax) := by
      refine (norm_Ad_le' g _).trans ?_
      have hx5 : x + unit _ μ' + unit _ ν ∈ enl q m := h5
      exact mul_le_mul (hCUle μ' x) (hd ν (x + unit _ μ') h4 hx5) (norm_nonneg _) hCU0
    have e2 : ‖Ad g (B' ν (x + unit _ μ')) - B' ν x‖ ≤ ‖Ad g (B ν (x + unit _ μ')) - B ν x‖ +
        CU * (2 * zmax) + 2 * zmax := by
      rw [hsplit]
      refine (norm_sub_le _ _).trans ?_
      have := norm_add_le (Ad g (B ν (x + unit _ μ')) - B ν x) (Ad g (B' ν (x + unit _ μ') - B ν (x + unit _ μ')))
      linarith [hd ν x h1 h3]
    have f1 := mul_le_mul_of_nonneg_left (hup μ x h1 h2) (by positivity : (0 : ℝ) ≤ Lj)
    have f2 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ Lj ^ 2)
    have hDexp : D * zmax = 2 * Lj * zmax + Lj ^ 2 * (2 * CU * zmax) + Lj ^ 2 * (2 * zmax) := by rw [hD]; ring
    nlinarith

/-- `e^{1/2} ≤ 2`. -/
lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.log_two_gt_d9
  calc Real.exp (1 / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (by linarith)
    _ = 2 := Real.exp_log (by norm_num)

/-- **The transports of a quadruple small on `□̃^m` at most double the norms** on the bonds of `□̃^m`, for `c ≤ 1/4`:
`𝐔 = e^{iB}U₀` there, `U₀ = v⁻¹e^{iA}v'` unitary, `‖e^{±iB}‖ ≤ e^{‖B‖}`, `‖B‖ ≤ α₁ < c`, and `e^{1/2} ≤ 2`. -/
lemma qSmall_Ad_le {c : ℝ} (hc : c ≤ 1 / 4) {m : ℕ} {q : Cube S hM hR} {Φ : Quad S N}
    (hΦ : Φ ∈ QSmall G c m q) {μ : Fin 4} {z : Site (SequenceAverages.N0 S)} (hz : z ∈ enl q m)
    (hz' : z + unit _ μ ∈ enl q m) (Z : Mat) :
    ‖Ad (Φ.U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Φ.U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB, A, v, hv, hA, -, hgauge, hval, -⟩ := hΦ
  have hW : Φ.U μ z = expU (Complex.I • B μ z) * U0 μ z := hUB μ z hz hz'
  have hU0 : U0 μ z = (v z)⁻¹ * expU (Complex.I • A μ z) * v (z + unit _ μ) := by
    have h := hgauge μ z hz hz'
    rw [← h]
    show U0 μ z = (v z)⁻¹ * (v z * U0 μ z * (v (z + unit _ μ))⁻¹) * v (z + unit _ μ)
    group
  have hAexp : expU (Complex.I • A μ z) ∈ G.carrier := by
    have := (hA μ z).2 1
    rwa [Complex.ofReal_one, mul_one] at this
  have hunit : ((U0 μ z : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [hU0, Units.val_mul, Units.val_mul]
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (G.unitary (v z)⁻¹ (G.carrier.inv_mem (hv z)))
      (G.unitary (expU (Complex.I • A μ z)) hAexp)) (G.unitary (v (z + unit _ μ)) (hv (z + unit _ μ)))
  have hunit' : (((U0 μ z)⁻¹ : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
    rw [hU0, mul_inv_rev, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul]
    exact Submonoid.mul_mem _ (G.unitary (v (z + unit _ μ))⁻¹ (G.carrier.inv_mem (hv (z + unit _ μ))))
      (Submonoid.mul_mem _ (G.unitary (expU (Complex.I • A μ z))⁻¹ (G.carrier.inv_mem hAexp))
        (G.unitary (v z) (hv z)))
  -- `‖B‖ ≤ c`
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (q.1 : ℕ) := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hBn : ‖B μ z‖ ≤ 1 / 4 := by
    have h1 := (hval μ z hz hz').2
    have : ‖B μ z‖ ≤ (S.L : ℝ) ^ (q.1 : ℕ) * ‖B μ z‖ := le_mul_of_one_le_left (norm_nonneg _) hL1
    linarith
  have hE : ‖((expU (Complex.I • B μ z) : GLN) : Mat)‖ * ‖(((expU (Complex.I • B μ z))⁻¹ : GLN) : Mat)‖ ≤ 2 := by
    rw [expU_val, expU_inv_val]
    have h1 := norm_exp_le_of_one norm_one_mat_le (Complex.I • B μ z)
    have h2 := norm_exp_le_of_one norm_one_mat_le (-(Complex.I • B μ z))
    rw [norm_neg, norm_I_smul'] at h2
    rw [norm_I_smul'] at h1
    calc ‖NormedSpace.exp (Complex.I • B μ z)‖ * ‖NormedSpace.exp (-(Complex.I • B μ z))‖
        ≤ Real.exp ‖B μ z‖ * Real.exp ‖B μ z‖ := mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * ‖B μ z‖) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 2 := exp_half_le_two
  rw [hW]
  constructor
  · rw [Ad_mul]
    refine (norm_Ad_le' _ _).trans ?_
    rw [SupportCont.opNorm_Ad_unitary hunit]
    exact mul_le_mul_of_nonneg_right hE (norm_nonneg _)
  · rw [mul_inv_rev, Ad_mul, SupportCont.opNorm_Ad_unitary hunit']
    refine (norm_Ad_le' _ _).trans ?_
    rw [inv_inv, mul_comm ‖(((expU (Complex.I • B μ z))⁻¹ : GLN) : Mat)‖]
    exact mul_le_mul_of_nonneg_right hE (norm_nonneg _)

/-- **`𝔔_u` is a family of local domains** (`lem:local-units`(i)), for `c_cube ≤ 1/256`: the membership depends on the
configuration on the bonds of `□̃⁹` only, and `QSmall` is open among the `𝔤^c`-valued quadruples (`qSmall_open`). -/
theorem qu_localDomains (hG : G.LieInput) {ccube : ℝ} (hc : ccube ≤ 1 / 256) :
    IsLocalDomains G (Qu (hM := hM) (hR := hR) G ccube) := by
  refine ⟨fun q r Φ Φ' hEq => ?_, fun q r U v hv hmem => ?_⟩
  · unfold Qu
    split_ifs with hr
    · subst hr
      constructor
      · rintro ⟨α, α₁, h1, h2, h3, U0, B, hUB, hSW⟩
        exact ⟨α, α₁, h1, h2, h3, U0, B, fun μ x hx hx' => ((hEq.2.1 μ x hx hx').1).symm.trans (hUB μ x hx hx'),
          hSW⟩
      · rintro ⟨α, α₁, h1, h2, h3, U0, B, hUB, hSW⟩
        exact ⟨α, α₁, h1, h2, h3, U0, B, fun μ x hx hx' => ((hEq.2.1 μ x hx hx').1).trans (hUB μ x hx hx'), hSW⟩
    · exact Iff.rfl
  · unfold Qu at hmem ⊢
    split_ifs with hr
    · rw [if_pos hr] at hmem
      exact qSmall_open hG hc 9 q U hv hmem
    · exact Eventually.of_forall fun _ _ => Set.mem_univ _

end WalkFamilies
end CoreLean

end
