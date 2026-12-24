module

public import CoreLean.RetainedUnitLatticeFinal
public import CoreLean.US8b
public import CoreLean.LAIVReal

@[expose] public section

/-! # The bilinear form of the unit lattice at the background is real and symmetric

BALABAN_CORE.tex, `def:unit-form`(iii) and `def:unit-walks`(iii): at a regular gauge field `U` with its current
`J = J(U)`, `⟨X, Δ^{(n)}Y⟩` is real and symmetric for functions `X`, `Y` on the bonds with values in `𝔤` which vanish off
`𝖻(𝒪)`. The operators `(QG₁Q^*)^{-1}` and `H₁` preserve `𝔤` (`reality_side_reblock`), `G₁` is symmetric
(`landau_side_reblock`), `C̃^{(2)}` is a symmetric form with values in `𝔤` (`Ct2bil_mem_lie`), and `𝐆^{(2)}` is a sum of
`tr B̄X B̄Y` with `B̄` with values in `𝔤` (`Btil_real_step`). The constants are chosen as in `unit_lattice_i_bg`. -/

open scoped Matrix.Norms.L2Operator Matrix
open Filter Topology

namespace CoreLean

namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

open Lattices SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete WalkLocal CompressedInverse
  MultiscaleAverages

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Second

variable {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k)

include hG hh hm hj

/-- **`C̃^{(2)}(B)(c) ∈ 𝔤`** for `B` with values in `𝔤`, in a real setting. -/
lemma Ct2_mem_lie (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) {B : Form1 N (nn h m k j)} (hB : ∀ ν z, B ν z ∈ G.lie)
    {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) : σ.Ct2 B c ∈ G.lie := by
  have H := coordBondHyp σ hh hm hj hc
  have hcl := GaugeGroup.isClosed_lie hGc
  set f : Form1 N (nn h m k j) → Mat := fun B' => Ct σ.Vref B' (cm h m k j c) c.1 h with hf
  have hfa : AnalyticAt ℂ f 0 := Ct_analyticOn H hrM 0 (by
    show normC _ _ _ 0 < r0 h rM
    rw [normC_zero]; exact r0_pos hrM)
  have hline : ∀ s : ℂ, HasDerivAt (fun u : ℂ => u • B) B s := fun s => by simpa using (hasDerivAt_id s).smul_const B
  -- `f(tB) ∈ 𝔤` for the real `t` near a real `t₀` near `0`
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, AnalyticAt ℂ f ((t : ℂ) • B) ∧ f ((t : ℂ) • B) ∈ G.lie := by
    have hc0 : Continuous fun t : ℝ => ((t : ℂ)) • B := Complex.continuous_ofReal.smul continuous_const
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, ‖((t : ℂ)) • B‖ < r0 h rM := by
      refine hc0.norm.continuousAt.eventually (gt_mem_nhds ?_)
      simpa using r0_pos (h := h) hrM
    filter_upwards [h1] with t ht
    have hn := lt_of_le_of_lt (normC_le_norm (h := h) (cm h m k j c) c.1 _) ht
    exact ⟨Ct_analyticOn H hrM _ hn, Ct_mem_lie H hG hGc hLog hrM hrMG
      (fun ν z hb => coord_A_mem_lie σ hreal hLog hrM hrMG hc hb) (fun ν z => G.smul_mem_lie (hB ν z) t) hn⟩
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, fderiv ℂ f ((t : ℂ) • B) B ∈ G.lie := by
    filter_upwards [hnear.eventually_nhds] with t ht
    have ha := ht.self_of_nhds.1
    have hφ : HasDerivAt (fun u : ℂ => f (((t : ℂ) + u) • B)) (fderiv ℂ f ((t : ℂ) • B) B) 0 := by
      have hl : HasDerivAt (fun u : ℂ => ((t : ℂ) + u) • B) B 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_add (t : ℂ)).smul_const B
      exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ) hl (by simp)
    refine hasDerivAt_mem_lie hG hcl hφ ?_
    have hs : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 t) := by
      have h : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 (t + 0)) := tendsto_const_nhds.add tendsto_id
      rwa [add_zero] at h
    filter_upwards [hs.eventually ht] with s hs'
    have := hs'.2
    push_cast at this
    exact this
  have hg := (hfa.fderiv.differentiableAt.hasFDerivAt).clm_apply (hasFDerivAt_const B (0 : Form1 N (nn h m k j)))
  have hψ := hg.comp_hasDerivAt_of_eq (0 : ℂ) (hline 0) (by simp)
  simp only [add_apply, ContinuousLinearMap.comp_apply, zero_apply,
    map_zero, zero_add, ContinuousLinearMap.flip_apply] at hψ
  have h2 := hasDerivAt_mem_lie hG hcl hψ h1
  have e : σ.Ct2 B c = (((2 : ℝ)⁻¹ : ℝ) : ℂ) • fderiv ℂ (fderiv ℂ f) 0 B B := by
    push_cast; rfl
  rw [e]
  exact G.smul_mem_lie h2 _

/-- **`C̃^{(2)}(X, Y)(c)` is symmetric and has values in `𝔤`** for `X`, `Y` with values in `𝔤`. -/
lemma Ct2bil_symm_mem (hGc : IsClosed G.mats) (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r →
      (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) {X Y : Form1 N (nn h m k j)} (hX : ∀ ν z, X ν z ∈ G.lie)
    (hY : ∀ ν z, Y ν z ∈ G.lie) {c : Fin 4 × CoarseL h m k j} (hc : c ∈ σ.cset) :
    Ct2bil σ.Vref X Y (cm h m k j c) c.1 h = Ct2bil σ.Vref Y X (cm h m k j c) c.1 h ∧
      Ct2bil σ.Vref X Y (cm h m k j c) c.1 h ∈ G.lie := by
  have H := coordBondHyp σ hh hm hj hc
  have hs := Ct2bil_comm_of_analytic σ.Vref (cm h m k j c) c.1 h
    (Ct_analyticOn H hrM 0 (by
    show normC _ _ _ 0 < r0 h rM
    rw [normC_zero]; exact r0_pos hrM)) X Y
  refine ⟨hs, ?_⟩
  have h1 := Ct2bil_symm_eq σ.Vref X Y (cm h m k j c) c.1 h
  rw [← hs] at h1
  have m1 := Ct2_mem_lie hG σ hh hm hj hGc hreal hLog hrM hrMG
    (B := X + Y) (fun ν z => hG.add_mem _ (hX ν z) _ (hY ν z)) hc
  have m2 := Ct2_mem_lie hG σ hh hm hj hGc hreal hLog hrM hrMG hX hc
  have m3 := Ct2_mem_lie hG σ hh hm hj hGc hreal hLog hrM hrMG hY hc
  have m4 : Ct2 σ.Vref (X + Y) (cm h m k j c) c.1 h - Ct2 σ.Vref X (cm h m k j c) c.1 h -
      Ct2 σ.Vref Y (cm h m k j c) c.1 h ∈ G.lie := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    exact hG.add_mem _ (hG.add_mem _ m1 _ (G.neg_mem_lie m2)) _ (G.neg_mem_lie m3)
  rw [← h1] at m4
  have e : Ct2bil σ.Vref X Y (cm h m k j c) c.1 h = (((2 : ℝ)⁻¹ : ℝ) : ℂ) •
      (Ct2bil σ.Vref X Y (cm h m k j c) c.1 h + Ct2bil σ.Vref X Y (cm h m k j c) c.1 h) := by
    rw [← two_smul ℂ, smul_smul]; push_cast; rw [inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [e]
  exact G.smul_mem_lie m4 _

end Second

omit [NeZero N] in
lemma herm_of_mem_lie {X : Mat} (hX : X ∈ G.lie) : Xᴴ = X := (GaugeGroup.mem_lie_iff.1 hX).2

omit [NeZero N] in
lemma pairLB_mulW_symm (S : SeqDom) (w : LBond S → ℂ) (X Y : LBond S → Mat) :
    pairLB S N X (mulW w Y) = pairLB S N Y (mulW w X) := by
  change wpair _ X _ = wpair _ Y _
  rw [wpair_apply, wpair_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [mulW, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_smul, ntr, Matrix.trace_smul]
  rw [Matrix.trace_mul_comm]

/-- **The form of the unit lattice at the background is real and symmetric** (see the module documentation). -/
theorem unitBil_background (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) :
    ∃ (M₁ R₁ : ℕ) (ϱ a₉ : ℝ), 0 < a₉ ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → M₁ ≤ S.L ^ S.mM →
      6 * S.L * R₁ * M₁ ≤ S.R * S.L ^ S.mM → ϱ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (oldSeq S n).IsWide Set.univ →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 < α₀ → RetainedGauge.RegularField S hG U α₀ →
      ((S.L ^ S.mM : ℕ) : ℝ) * α₀ ≤ a₉ →
    ∀ {rM r : ℝ}, 0 < rM →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r →
        (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
      rM ≤ r / (16 * Lr (hS S)) →
    ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = RetainedGauge.averaged S U n → σ.IsReal →
    ∀ X Y : Form1 N (nn (hS S) S.mT S.k n), (∀ μ z, X μ z ∈ G.lie) → (∀ μ z, Y μ z ∈ G.lie) →
      (∀ ν z, (ν, z) ∉ bO S n → X ν z = 0) → (∀ ν z, (ν, z) ∉ bO S n → Y ν z = 0) →
      (unitBil hG S n Set.univ U (current (aC (oldSeq S n)) hG U) σ X Y).im = 0 ∧
      unitBil hG S n Set.univ U (current (aC (oldSeq S n)) hG U) σ X Y =
        unitBil hG S n Set.univ U (current (aC (oldSeq S n)) hG U) σ Y X := by
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  set h := hS R₀ with hhdef
  have hLh : R₀.L = 2 * h + 1 := SequenceAverages.L_eq R₀
  have hh1 : 1 ≤ h := by omega
  obtain ⟨M₁L, R₁L, -, h21L, ϱL, hT⟩ := retained_landau_operators R₀ G hGc hG hconn
    (ā₀ := 1) (cPair := 1) (c₄ := 1) (cRS := 1) (cDiv := 1) one_pos one_pos one_pos one_pos one_pos
  obtain ⟨a₂, δ', B', ha₂, -, -, Bβ', hside⟩ := landau_side_reblock hG hT
  obtain ⟨a₃, m₃, ha₃, hrealS⟩ := reality_side_reblock hG hGc hconn hL3 hT
  obtain ⟨a₅, m₅, ha₅, hQrS⟩ := Qreal_reblock hG hGc hconn R₀.L hL3
  have hexL : ∃ m, M₁L ≤ R₀.L ^ m := ⟨M₁L, (Nat.lt_pow_self (by omega : 1 < R₀.L)).le⟩
  obtain ⟨m₁, R₁P, ρP, cBox, BBox, hmMin, hm₁2, h21P, hρP, hcBox, hBBox, -, hFields⟩ :=
    RetainedVariational.retained_plaquette_fields R₀ hG hGc hconn (max (Nat.find hexL) (max m₃ m₅))
  obtain ⟨c₅, B₂, a₇, B_H, C₆, a₈, B₅, -, -, -, -, -, -, -, hF⟩ := hFields
  obtain ⟨εP, hεP, hRegP⟩ := RetainedRegionalRegularAverages.retained_regional_plaq_averages G hGc h hh1
  obtain ⟨εR, hεR, hRegR⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc h hh1
  obtain ⟨c₀, hc₀, hBtS⟩ := Btil_real_step hG hGc h
  set Lr' : ℝ := (R₀.L : ℝ) with hLr'
  have hLr0 : (0 : ℝ) < Lr' := by rw [hLr']; exact_mod_cast R₀.Lpos
  set Cpf : ℝ := RetainedVariational.retainedPlaquetteCoefficient R₀.L R₁P BBox with hCpf
  have hCpf1 : 1 ≤ Cpf := le_max_left _ _
  set bP : ℝ := (20 * Lr' + 3 * R₁P) * Lr' ^ m₁ * Lr' ^ 3 with hbP
  have hbP0 : 0 < bP := by rw [hbP]; positivity
  have ham : 0 < min a₂ (min a₃ a₅) := lt_min ha₂ (lt_min ha₃ ha₅)
  set a₉ : ℝ := min (min (cBox / bP) (min a₂ (min a₃ a₅) / (Cpf + Lr' ^ 3))) (min c₀ (min εP (εR / Lr' ^ 2))) with ha₉
  have ha₉0 : 0 < a₉ := lt_min (lt_min (div_pos hcBox hbP0) (div_pos ham (by positivity)))
    (lt_min hc₀ (lt_min hεP (div_pos hεR (by positivity))))
  refine ⟨R₀.L ^ (m₁ + 3), max R₁L R₁P, max ϱL ρP, a₉, ha₉0, ?_⟩
  intro S n hSL hn hMM hRM6 hϱ hW U α₀ hα₀ hU hMα rM r hrM hLog hrMG σ hσ hreal X Y hX hY hX0 hY0
  -- the step: block exponents, separations, sizes
  have hhS : hS S = h := hS_eq_of_L hSL
  have hL3S : 3 ≤ S.L := S.three_le_L
  have hLS : (S.L : ℝ) = Lr' := by rw [hLr']; exact_mod_cast hSL
  have hLpos : 0 < S.L := S.Lpos
  have hMM' : S.L ^ (m₁ + 3) ≤ S.L ^ S.mM := by rwa [← hSL] at hMM
  have hm₁M3 : m₁ + 3 ≤ S.mM := S.le_mM_of_pow_le hMM'
  have hm₁M : m₁ ≤ S.mM := by omega
  have hmMT : S.mM ≤ S.mT := S.mM_le
  have hmL : Nat.find hexL ≤ m₁ := le_trans (le_max_left _ _) hmMin
  have hm₃ : m₃ ≤ m₁ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hmMin
  have hm₅ : m₅ ≤ m₁ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hmMin
  have hM1S : M₁L ≤ S.L ^ m₁ := by
    rw [hSL]; exact (Nat.find_spec hexL).trans (Nat.pow_le_pow_right R₀.Lpos hmL)
  have hRMm : 6 * S.L * max R₁L R₁P * S.L ^ m₁ ≤ S.R * S.L ^ S.mM :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLpos (Nat.le_add_right m₁ 3))).trans
      (by rw [hSL] at hRM6 ⊢; exact hRM6)
  have hR1pos : 4 ≤ max R₁L R₁P := le_trans (by omega) (le_max_left _ _)
  have hRm : R₁L * S.L ^ m₁ ≤ S.R * S.L ^ S.mM := by
    calc R₁L * S.L ^ m₁ ≤ max R₁L R₁P * S.L ^ m₁ := Nat.mul_le_mul_right _ (le_max_left _ _)
      _ ≤ 6 * S.L * max R₁L R₁P * S.L ^ m₁ :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
      _ ≤ _ := hRMm
  have hLm1 : 1 ≤ S.L ^ m₁ := Nat.one_le_pow _ _ hLpos
  have hbig : 6 * S.L * 4 * 1 ≤ 6 * S.L * max R₁L R₁P * S.L ^ m₁ :=
    Nat.mul_le_mul (Nat.mul_le_mul_left (6 * S.L) hR1pos) hLm1
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hRM5n : 5 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hRM5 : (5 : ℝ) * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM5n
  have hϱL : ϱL ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (le_max_left _ _).trans hϱ
  have h10' : 10 * S.L ^ m₁ < S.L ^ S.mT := S.ten_mul_pow_lt_pow_mT hMM'
  have h21R : 21 * S.L ≤ (retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (retained_base_cells (S := oldSeq S n) hm₁M)).R := by
    show 21 * S.L ≤ S.R * S.L ^ (S.mM - m₁)
    have e : S.R * S.L ^ S.mM = S.R * S.L ^ (S.mM - m₁) * S.L ^ m₁ := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm₁M]
    rw [e] at hRMm
    have h6 := Nat.le_of_mul_le_mul_right hRMm (pow_pos hLpos m₁)
    have h7 := Nat.mul_le_mul_left (6 * S.L) hR1pos
    linarith only [h6, h7]
  have hnl : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l := by
    intro l
    unfold nn
    rw [← SequenceAverages.L_eq]
    have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - l)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hLe := SequenceAverages.L_eq S
    have h3 : 3 * S.L ≤ S.L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hL3S
    omega
  have hh1S : 1 ≤ hS S := by rw [hhS]; exact hh1
  have hmT1 : 1 ≤ S.mT := S.one_le_mT
  -- the reblock
  have hWR := (isWide_reblock (oldSeq S n) m₁ hm₁M (retained_base_cells (S := oldSeq S n) hm₁M) Set.univ).2 hW
  have hDR := fun (hM' : 12 ≤ S.L ^ m₁) (hR' : 12 * S.L ≤ (retainedBaseReblock (oldSeq S n) m₁ hm₁M
      (retained_base_cells (S := oldSeq S n) hm₁M)).R) =>
    gridDirichlet_reblock (oldSeq S n) m₁ hm₁M (retained_base_cells (S := oldSeq S n) hm₁M) (Or.inl rfl) hM' hR'
  have hUold := regularField_oldSeq hG S n hU
  -- numerics of the smallness
  have hM1 : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ hLpos
  have hα₀a : α₀ ≤ a₉ := le_trans (le_mul_of_one_le_left hα₀.le hM1) hMα
  have hLmα : (S.L : ℝ) ^ m₁ * α₀ ≤ a₉ := by
    have : (S.L : ℝ) ^ m₁ ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
      push_cast; exact pow_le_pow_right₀ (by exact_mod_cast hLpos) hm₁M
    exact le_trans (mul_le_mul_of_nonneg_right this hα₀.le) hMα
  have hA1 : a₉ ≤ cBox / bP := (min_le_left _ _).trans (min_le_left _ _)
  have hA2 : a₉ ≤ min a₂ (min a₃ a₅) / (Cpf + Lr' ^ 3) := (min_le_left _ _).trans (min_le_right _ _)
  have hA3 : a₉ ≤ c₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hA4 : a₉ ≤ εP := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hA5 : a₉ ≤ εR / Lr' ^ 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCL0 : 0 < Cpf + Lr' ^ 3 := by positivity
  set α' : ℝ := Cpf * α₀ with hα'
  set γJ : ℝ := (S.L : ℝ) ^ 3 * α₀ with hγJ
  have hα'0 : 0 ≤ α' := by positivity
  have hγJ0 : 0 ≤ γJ := by positivity
  have hsm2 : (S.L : ℝ) ^ m₁ * α' + γJ ≤ min a₂ (min a₃ a₅) := by
    have e1 : (S.L : ℝ) ^ m₁ * α' = Cpf * ((S.L : ℝ) ^ m₁ * α₀) := by rw [hα']; ring
    have e2 : γJ ≤ Lr' ^ 3 * a₉ := by rw [hγJ, hLS]; exact mul_le_mul_of_nonneg_left hα₀a (by positivity)
    have e3 : Cpf * ((S.L : ℝ) ^ m₁ * α₀) ≤ Cpf * a₉ := mul_le_mul_of_nonneg_left hLmα (by positivity)
    have e4 := (le_div_iff₀ hCL0).1 hA2
    rw [e1]; linarith only [e2, e3, e4]
  have hsmA := hsm2.trans (min_le_left _ _)
  have hsmB := hsm2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsm5 : (S.L : ℝ) ^ m₁ * α' ≤ a₅ :=
    (le_add_of_nonneg_right hγJ0).trans (hsm2.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hbox : bP * α₀ ≤ cBox := by
    have := (le_div_iff₀ hbP0).1 (hα₀a.trans hA1); linarith only [this]
  have hαR : (S.L : ℝ) ^ 2 * α₀ ≤ εR := by
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < Lr' ^ 2)).1 (hα₀a.trans hA5)
    rw [hLS]; linarith only [h1]
  -- the reblock regularity (`lem:plaquette-fields`)
  have hFapp := hF (oldSeq S n) hSL hm₁M (by
      refine max_le ((le_max_right _ _).trans hϱ) ?_
      have : 6 * S.L * R₁P * S.L ^ m₁ ≤ S.R * S.L ^ S.mM :=
        le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right _ _))) hRMm
      have hc : ((6 * S.L * R₁P * S.L ^ m₁ : ℕ) : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at hc
      rw [hLS] at hc
      have e : (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) = (S.R : ℝ) * Lr' ^ S.mM := by
        push_cast; rw [← hLS]; rfl
      rw [e]; linarith) h10'
  obtain ⟨-, hFU, -⟩ := hFapp
  have hRW0 := (hFU U α₀ hα₀ hUold hbox).1 _ le_rfl
  have transport : ∀ {R R' : SeqDom} (e : R = R') (V : Config N (SequenceAverages.N0 R)),
      R.toDomSeq.RegWide G m₁ V (Cpf * α₀) Set.univ true →
      R'.toDomSeq.RegWide G m₁ (cast (congrArg (fun F => Config N (SequenceAverages.N0 F)) e) V) (Cpf * α₀)
        Set.univ true := by
    intro R R' e V hV; cases e; exact hV
  have hRW := transport (Lattices.SeqDom.truncate_full (retainedBaseReblock (oldSeq S n) m₁ hm₁M
    (retained_base_cells (S := oldSeq S n) hm₁M))) U hRW0
  have hcU : cast (congrArg (fun F => Config N (SequenceAverages.N0 F))
      (Lattices.SeqDom.truncate_full (retainedBaseReblock (oldSeq S n) m₁ hm₁M
        (retained_base_cells (S := oldSeq S n) hm₁M)))) U = U := cast_eq _ _
  rw [hcU] at hRW
  have hReg : (retainedBaseReblock (oldSeq S n) m₁ hm₁M (retained_base_cells (S := oldSeq S n) hm₁M)).toDomSeq.RegWide
      G m₁ U α' Set.univ := fun j hj c s hc hZ => by
    obtain ⟨u, A, h1, h2, h3, -⟩ := hRW j hj c s hc hZ
    exact ⟨u, A, h1, h2, h3, fun h' => by cases h'⟩
  have hJ := current_lieC_of_G hG (oldSeq S n) hGc hconn hU.1
  have hJγ : ∀ i x, vectorBlockSpacing (oldSeq S n) x ^ 3 * ‖current (aC (oldSeq S n)) hG U i x‖ ≤ γJ :=
    retained_critical_reference_current_norm (S := oldSeq S n) hG U hUold hRM4
  -- the Landau side and the reality
  obtain ⟨-, hK, hL, -, -, hGs, -⟩ := hside (oldSeq S n) m₁ hm₁M hSL hM1S hRm hϱL h10' Set.univ hWR hDR
    U α' γJ hα'0 hγJ0 hU.1 hReg hJ hJγ hsmA
  obtain ⟨hTop, hrealH⟩ := hrealS (oldSeq S n) m₁ hm₁M hSL hM1S hRm hϱL h10' hm₃ h21R hnl Set.univ hWR hDR U α' γJ
    hα'0 hγJ0 hU.1 hReg hJ hJγ hsmB
  have hQr := hQrS (oldSeq S n) m₁ hm₁M hSL h10' hm₅ h21R hnl Set.univ hWR hDR U α' hα'0 hU.1 hReg hsm5
  set J := current (aC (oldSeq S n)) hG U with hJdef
  have hT1 : ∀ A ∈ retainedRealForms (S := oldSeq S n) hG Set.univ, piF1 hG ((oldSeq S n).ef ⁻¹' Set.univ)
      (dirichletG1Operator (S := oldSeq S n) hG Set.univ U J (piF1 hG ((oldSeq S n).ef ⁻¹' Set.univ) A)) ∈
        retainedRealForms (S := oldSeq S n) hG Set.univ :=
    fun A hA => by rw [hA.1]; exact hTop A hA
  have hG1 := retainedFluctuation_cinv_mem_real (S := oldSeq S n) hG Set.univ U _ hK hT1
  have hLre : ∀ ν : LBond (oldSeq S n) → Mat, (∀ c, ν c ∈ G.lie) → ∀ c,
      retainedLayerInverseL (S := oldSeq S n) hG Set.univ U (dirichletG1 (S := oldSeq S n) hG Set.univ U J) ν c ∈ G.lie :=
    fun ν hν => retainedLayerInverseL_mem_lie (S := oldSeq S n) hG Set.univ U _ (fun A hA => hQr A hA.2) hG1
      (cinv_P (T := dirichletG1Operator (S := oldSeq S n) hG Set.univ U J)
        (piF1_idem hG ((oldSeq S n).ef ⁻¹' Set.univ))) ν hν
  have hXe := embB_mem_lie S n hX
  have hYe := embB_mem_lie S n hY
  -- the first term
  have h1im : (pairLB (oldSeq S n) N (embB S n X) (firstOp hG S n Set.univ U J (embB S n Y))).im = 0 := by
    have hF : ∀ c, firstOp hG S n Set.univ U J (embB S n Y) c ∈ G.lie := fun c => by
      have h2 : (((c.ac : ℝ) : ℂ) ^ 2)⁻¹ • embB S n Y c ∈ G.lie := by
        have e : (((c.ac : ℝ) : ℂ) ^ 2)⁻¹ = (((c.ac ^ 2)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
        rw [e]
        exact G.smul_mem_lie (hYe c) _
      show retainedLayerInverseL (S := oldSeq S n) hG Set.univ U (dirichletG1 (S := oldSeq S n) hG Set.univ U J)
        (embB S n Y) c - (((c.ac : ℝ) : ℂ) ^ 2)⁻¹ • embB S n Y c ∈ G.lie
      rw [sub_eq_add_neg]
      exact hG.add_mem _ (hLre _ hYe c) _ (G.neg_mem_lie h2)
    change (wpair (fun c : LBond (oldSeq S n) => ((c.ac ^ 4 : ℝ) : ℂ)) _ _).im = 0
    exact CoreLean.BlockFormDirichlet.wpair_real _ _ _ (fun c => herm_of_mem_lie (hXe c)) (fun c => herm_of_mem_lie (hF c))
  have h1s : pairLB (oldSeq S n) N (embB S n X) (firstOp hG S n Set.univ U J (embB S n Y)) =
      pairLB (oldSeq S n) N (embB S n Y) (firstOp hG S n Set.univ U J (embB S n X)) := by
    simp only [firstOp, LinearMap.sub_apply, map_sub]
    rw [pairLB_mulW_symm (oldSeq S n) _ (embB S n X)]
    have h := retainedLayerInverseL_symm (S := oldSeq S n) hG Set.univ U _ hL hGs (embB S n X) (embB S n Y)
    exact congrArg (· - _) (h.symm.trans (pairLB_symm (oldSeq S n) N _ _))
  -- the term of the current
  have hJre : ∀ i x, J i x ∈ G.lie := fun i x => current_mem_lie hG _ (fun μ y => hU.1 μ y) i x
  have hCt := fun {c} (hc : c ∈ σ.cset) =>
    Ct2bil_symm_mem hG σ hh1S hmT1 hn hGc hreal hLog hrM hrMG hX hY hc
  have h2h := hmap_mem_lie σ hh1S hmT1 hn hG hGc hreal hLog hrM hrMG
    (D := fun c => Ct2bil σ.Vref X Y (cm (hS S) S.mT S.k n c) c.1 (hS S)) fun c hc => (hCt hc).2
  have h2im : (pairForm1 (aC (oldSeq S n)) (dirichletH1 (S := oldSeq S n) hG Set.univ U J
      (embB S n (σ.hmap fun c => Ct2bil σ.Vref X Y (cm (hS S) S.mT S.k n c) c.1 (hS S)))) J).im = 0 := by
    have hH := (hrealH _ (embB_mem_lie S n h2h)).2
    refine (congrArg Complex.im (pairForm1_apply' (n := SequenceAverages.N0 (oldSeq S n)) (aC (oldSeq S n)) _ J)).trans ?_
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun μ _ => ?_
    refine (congrArg Complex.im (wpair_apply _ _ _)).trans ?_
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    have e : aC (oldSeq S n) ^ 4 = ((a0 (oldSeq S n) ^ 4 : ℝ) : ℂ) := by push_cast; rfl
    rw [e, Complex.im_ofReal_mul]
    exact mul_eq_zero_of_right _ (SFBounds.ntr_herm_im (herm_of_mem_lie (hH μ x)) (herm_of_mem_lie (hJre μ x)))
  have h2s : (σ.hmap fun c => Ct2bil σ.Vref X Y (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
      σ.hmap fun c => Ct2bil σ.Vref Y X (cm (hS S) S.mT S.k n c) c.1 (hS S) := by
    unfold CoordSetting.hmap
    exact Finset.sum_congr rfl fun c hc => congrArg (fun Z => deltaB (cb (hS S) S.mT S.k n c) (σ.qinv c Z)) (hCt hc).1
  -- the term of the averages
  have hRegP' : RetainedRegionalRegularAverages.RegionalPlaqAveragesAt G (hS S) εP := by rw [hhS]; exact hRegP
  have hRegR' : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) εR := by rw [hhS]; exact hRegR
  have hB := hBtS S hhS hRegP' hRegR' hU hα₀.le (hα₀a.trans hA4) hαR hRM4 hRM5 hn (hnl n) (hα₀a.trans hA3)
  have h3im : (G2bil S n σ.Vref X Y).im = 0 := by
    unfold G2bil
    rw [hσ, Complex.im_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun x _ => SFBounds.ntr_herm_im (herm_of_mem_lie (hB X hX hX0 y x))
      (herm_of_mem_lie (hB Y hY hY0 y x))
  have h3s : G2bil S n σ.Vref X Y = G2bil S n σ.Vref Y X := by
    unfold G2bil
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [ntr]
    rw [Matrix.trace_mul_comm]
  have key : ∀ a b c : ℂ, a.im = 0 → b.im = 0 → c.im = 0 → (a - 2 * b + c).im = 0 := fun a b c ha hb hc => by
    simp [ha, hb, hc]
  refine ⟨key _ _ _ h1im h2im h3im, ?_⟩
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) h1s (congrArg (fun F => 2 * pairForm1 (aC (oldSeq S n))
    (dirichletH1 (S := oldSeq S n) hG Set.univ U J (embB S n F)) J) h2s)) h3s

end RetainedUnit
end CoreLean
