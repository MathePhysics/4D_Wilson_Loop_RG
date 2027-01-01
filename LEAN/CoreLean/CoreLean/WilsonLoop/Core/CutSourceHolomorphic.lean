module

public import CoreLean.WilsonLoop.Core.BondLiftHolomorphic
public import CoreLean.WilsonLoop.Core.ChainSourceFrame
public import CoreLean.WilsonLoop.Core.SegmentAnalytic

/-!
# The source of the third field is holomorphic along a family of pairs

Core, `eq:cut-source`, `prop:chain-membership`(iii): the source `𝔧 = θ𝐉 + (1 - θ)Q_c^*θ₁μ` at a pair `(𝐔, 𝐉)` which depends holomorphically on a complex number.

* `Label.AreSmallOld.exists_analyticAt_pairSource`: **the source at a bond is holomorphic**, if the configuration is the transform of a small move of the trivial one in and between the blocks of the contributing bonds.
-/

@[expose] public section

open Filter Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators Transports Label PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

namespace Label.AreSmallOld

/-- **The source of the third field is holomorphic along a family of pairs** (Core, `eq:cut-source`, `prop:chain-membership`(iii)): for `L ≥ 3` and `K ≥ 1` there is `a > 0`, depending on `G`, `L`, and `K` only, with the following property. Let the pairs `(U z, J z)` be holomorphic at `z₀` where the source at the bond `(x, μ)` reads them. In and between the blocks of the contributing bonds `c` with `x` in their blocks let `U z₀` be the transform by `v` of `e^{ia₀A}` with `a_h‖A‖ ≤ a`, where `v` preserves `𝔤ᶜ` and `‖v‖‖v⁻¹‖ ≤ K`. Then the source at the bond is holomorphic at `z₀`. -/
theorem exists_analyticAt_pairSource (G : GaugeGroup N) [CompactSpace G.carrier] {L : ℕ} (hL₃ : 3 ≤ L) {K : ℝ} (hK : 1 ≤ K) :
    ∃ a > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L}, 1 ≤ 𝔟.eMc →
      ∀ {θ θ₁ : Site C.size → ℝ} {𝓔 : Type} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {U : 𝓔 → Config N C.size} {J : 𝓔 → Form1 N C.size} {z₀ : 𝓔} {v : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {x : Site C.size} {μ : Fin 4},
      (∀ y ∈ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n), v y ∈ G.lieCStabilizer ∧ ‖(v y : Matrix (Fin N) (Fin N) ℂ)‖ * ‖(((v y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)‖ ≤ K) →
      (∀ c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟], x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) → ∃ A : Form1 N C.size, ∀ b ∈ bondsIn (C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)),
        U z₀ b.1 b.2 = (expMul (C.spacing 0 : ℂ) A 1).gauge v b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a) →
      (∀ b ∈ bondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)), AnalyticAt ℂ (fun z ↦ (U z b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z₀) → AnalyticAt ℂ (fun z ↦ J z μ x) z₀ →
      AnalyticAt ℂ (fun z ↦ h𝒳.pairSource 𝔟 hL θ θ₁ (U z) (J z) μ x) z₀ := by
  classical
  obtain ⟨a₁, ha₁, hch⟩ : ∃ a > 0, HasGaugeCharts G L K a := exists_hasGaugeCharts G hL₃ hK
  obtain ⟨a₂, ha₂, hlift⟩ := exists_analyticAt_bondLift G hL₃
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = min (min (1 / 8) (a₁ / 8)) a₂ := ⟨_, rfl⟩
  have ha : 0 < a := by rw [ha_def]; exact lt_min (lt_min (by norm_num) (by linarith only [ha₁])) ha₂
  have haa₀ : a ≤ 1 / 8 := by rw [ha_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have haa₁ : a ≤ a₁ / 8 := by rw [ha_def]; exact (min_le_left _ _).trans (min_le_right _ _)
  have haa₂ : a ≤ a₂ := by rw [ha_def]; exact min_le_right _ _
  refine ⟨a, ha, fun {C} hCL {n ℓ P 𝒳 h𝒳 𝔟 hL} he {θ θ₁ 𝓔} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {U J z₀ v x μ} hv hA hUa hJa ↦ ?_⟩
  have hspos : 0 < C.spacing 0 := C.spacing_pos 0
  have hs₀ : (C.spacing 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hspos.ne'
  have hpow : 1 ≤ (C.L : ℝ) ^ P.oldOrder n := one_le_pow₀ (by exact_mod_cast C.L_pos)
  have hspow : C.spacing (P.oldOrder n) = (C.L : ℝ) ^ P.oldOrder n * C.spacing 0 := C.spacing_eq_pow_mul _
  have hmT : 2 ≤ outerSeq[h𝒳, hL, 𝔟].toSeqDom.mT := by
    change 2 ≤ C.mT
    have h₁ : C.eM₂ + 2 ≤ C.eM := C.eM₂_add_two_le
    have h₂ : C.eM ≤ C.mT := C.eM_le_mT
    omega
  -- the sites in the blocks of the contributing bonds lie near `x`
  have hcells {c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom} (hc : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟]) (hxc : x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) {y : Site C.size} (hy : y ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) :
      siteNbhd {y} 1 ⊆ siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n) := fun w hw ↦ by
    obtain ⟨y', hy', hwy⟩ : ∃ y' ∈ ({y} : Finset (Site C.size)), Blocks.dinf w y' ≤ 1 := mem_siteNbhd.1 hw
    rw [mem_singleton.1 hy'] at hwy
    have h₁ : Blocks.dinf y x + 1 ≤ C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n := dinf_add_one_le_of_mem_liftBonds he hc hxc hy
    have h₂ : Blocks.dinf w x ≤ Blocks.dinf w y + Blocks.dinf y x := Blocks.dinf_triangle w y x
    exact mem_siteNbhd.2 ⟨x, mem_singleton_self x, by omega⟩
  have hself (y : Site C.size) : y ∈ siteNbhd {y} 1 := subset_siteNbhd _ _ (mem_singleton_self y)
  -- the pairs in the gauge in which the configuration is near the trivial one
  obtain ⟨U', hU'⟩ : ∃ U' : 𝓔 → Config N C.size, ∀ z, U' z = (U z).gauge fun y ↦ (v y)⁻¹ := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨J', hJ'⟩ : ∃ J' : 𝓔 → Form1 N C.size, ∀ z, J' z = AdF1 (fun y ↦ (v y)⁻¹) (J z) := ⟨_, fun _ ↦ rfl⟩
  have hUU' (z : 𝓔) : (U' z).gauge v = U z := by
    funext ν y
    rw [hU']
    change v y * ((v y)⁻¹ * U z ν y * ((v (y + unit _ ν))⁻¹)⁻¹) * (v (y + unit _ ν))⁻¹ = U z ν y
    rw [inv_inv, mul_assoc, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]
  have hJJ' (z : 𝓔) : AdF1 v (J' z) = J z := by
    funext ν y
    rw [hJ']
    change Ad (v y) (Ad (v y)⁻¹ (J z ν y)) = J z ν y
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  have hU'a (b : Fin 4 × Site C.size) (hb : b ∈ bondsIn (siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n))) : AnalyticAt ℂ (fun z ↦ (U' z b.1 b.2 : Mat)) z₀ := by
    simp only [hU', Config.gauge, Units.val_mul]
    exact (analyticAt_const.fun_mul (hUa b hb)).fun_mul analyticAt_const
  have hJ'a : AnalyticAt ℂ (fun z ↦ J' z μ x) z₀ := by
    simp only [hJ', AdF1, Ad]
    exact (analyticAt_const.fun_mul hJa).fun_mul analyticAt_const
  have hA' (c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom) (hc : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟]) (hxc : x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) :
      ∃ A : Form1 N C.size, ∀ b ∈ bondsIn (C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)), U' z₀ b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a := by
    obtain ⟨A, hA₁⟩ : ∃ A : Form1 N C.size, ∀ b ∈ bondsIn (C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)), U z₀ b.1 b.2 = (expMul (C.spacing 0 : ℂ) A 1).gauge v b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a := hA c hc hxc
    refine ⟨A, fun b hb ↦ ⟨?_, (hA₁ b hb).2⟩⟩
    rw [hU']
    change (v b.2)⁻¹ * U z₀ b.1 b.2 * ((v (b.2 + unit _ b.1))⁻¹)⁻¹ = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2
    rw [(hA₁ b hb).1]
    change (v b.2)⁻¹ * (v b.2 * expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 * (v (b.2 + unit _ b.1))⁻¹) * ((v (b.2 + unit _ b.1))⁻¹)⁻¹ = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2
    rw [mul_assoc (v b.2), inv_mul_cancel_left, mul_inv_cancel_right]
  -- the averages stay in the charts near `z₀`
  have hcharts : ∀ᶠ z in 𝓝 z₀, ∀ c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟], x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) →
      IsGaugeChartAt ((U' z).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) (fun y ↦ v (y.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm)) c := by
    refine eventually_all.2 fun c ↦ eventually_imp_distrib_left.2 fun hc ↦ eventually_imp_distrib_left.2 fun hxc ↦ ?_
    obtain ⟨A, hA₁⟩ : ∃ A : Form1 N C.size, ∀ b ∈ bondsIn (C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)), U' z₀ b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a := hA' c hc hxc
    have hnear : ∀ᶠ z in 𝓝 z₀, ∀ b : Fin 4 × Site C.size, b ∈ bondsIn (C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) → (C.L : ℝ) ^ P.oldOrder n * ‖(U' z b.1 b.2 : Mat) - 1‖ < min (1 / 2) (a₁ / 2) := by
      refine eventually_all.2 fun b ↦ eventually_imp_distrib_left.2 fun hb ↦ ?_
      obtain ⟨hb₁, hb₂⟩ : b.2 ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) ∧ b.2 + unit _ b.1 ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) := mem_bondsIn.1 hb
      have hcont : ContinuousAt (fun z ↦ (C.L : ℝ) ^ P.oldOrder n * ‖(U' z b.1 b.2 : Mat) - 1‖) z₀ :=
        continuousAt_const.mul ((hU'a b (mem_bondsIn.2 ⟨hcells hc hxc hb₁ (hself _), hcells hc hxc hb₂ (hself _)⟩)).continuousAt.sub continuousAt_const).norm
      refine hcont.eventually_lt_const ?_
      obtain ⟨h₁, h₂⟩ : U' z₀ b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a := hA₁ b hb
      have h₃ : ‖(C.spacing 0 : ℂ) • A b.1 b.2‖ = C.spacing 0 * ‖A b.1 b.2‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hspos.le]
      have h₄ : (C.L : ℝ) ^ P.oldOrder n * (C.spacing 0 * ‖A b.1 b.2‖) ≤ a := by rwa [← mul_assoc, ← hspow]
      have h₅ : C.spacing 0 * ‖A b.1 b.2‖ ≤ (C.L : ℝ) ^ P.oldOrder n * (C.spacing 0 * ‖A b.1 b.2‖) := le_mul_of_one_le_left (mul_nonneg hspos.le (norm_nonneg _)) hpow
      have h₆ : ‖(U' z₀ b.1 b.2 : Mat) - 1‖ ≤ 2 * (C.spacing 0 * ‖A b.1 b.2‖) := by
        have h₇ : ‖((expU (Complex.I • ((C.spacing 0 : ℂ) • A b.1 b.2)) : GLN) : Mat) - 1‖ ≤ 2 * ‖(C.spacing 0 : ℂ) • A b.1 b.2‖ := norm_expU_I_smul_sub_one_le_two_mul (by rw [h₃]; linarith only [h₄, h₅, haa₀])
        rw [h₃, smul_smul] at h₇
        rw [h₁, expMul, Pi.one_apply, Pi.one_apply, mul_one]
        exact h₇
      have h₈ : (C.L : ℝ) ^ P.oldOrder n * ‖(U' z₀ b.1 b.2 : Mat) - 1‖ ≤ 2 * a := by
        have h₉ : (C.L : ℝ) ^ P.oldOrder n * ‖(U' z₀ b.1 b.2 : Mat) - 1‖ ≤ (C.L : ℝ) ^ P.oldOrder n * (2 * (C.spacing 0 * ‖A b.1 b.2‖)) := mul_le_mul_of_nonneg_left h₆ (zero_le_one.trans hpow)
        linarith only [h₉, h₄]
      exact h₈.trans_lt (lt_min (by linarith only [haa₀]) (by linarith only [haa₁, ha₁]))
    filter_upwards [hnear] with z hz
    refine isGaugeChartAt_of_eq_expMul_one (hCL.symm ▸ hch) ha₁.le (A := fun ν y ↦ (Complex.I * (C.spacing 0 : ℂ))⁻¹ • LogM (U' z ν y : Mat)) hc (fun b hb ↦ ?_) fun y hy ↦ (hv y (hcells hc hxc hy (hself y))).2
    have h₁ : (C.L : ℝ) ^ P.oldOrder n * ‖(U' z b.1 b.2 : Mat) - 1‖ < min (1 / 2) (a₁ / 2) := hz b hb
    have h₂ : ‖(U' z b.1 b.2 : Mat) - 1‖ ≤ (C.L : ℝ) ^ P.oldOrder n * ‖(U' z b.1 b.2 : Mat) - 1‖ := le_mul_of_one_le_left (norm_nonneg _) hpow
    have h₃ : ‖(U' z b.1 b.2 : Mat) - 1‖ < 1 / 2 := h₂.trans_lt (h₁.trans_le (min_le_left _ _))
    have hI : Complex.I * (C.spacing 0 : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hs₀
    refine ⟨?_, ?_⟩
    · refine Units.ext ?_
      rw [expMul, Pi.one_apply, Pi.one_apply, mul_one, expU_val, smul_smul, mul_inv_cancel₀ hI, one_smul]
      exact (exp_LogM (h₃.trans (by norm_num))).symm
    · have h₄ : ‖LogM (U' z b.1 b.2 : Mat)‖ ≤ 2 * ‖(U' z b.1 b.2 : Mat) - 1‖ := RegularAverages.norm_LogM_le h₃.le
      have h₅ : C.spacing (P.oldOrder n) * ‖(Complex.I * (C.spacing 0 : ℂ))⁻¹ • LogM (U' z b.1 b.2 : Mat)‖ = (C.L : ℝ) ^ P.oldOrder n * ‖LogM (U' z b.1 b.2 : Mat)‖ := by
        rw [norm_smul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hspos.le, hspow, mul_assoc, mul_inv_cancel_left₀ hspos.ne']
      rw [h₅]
      have h₆ : (C.L : ℝ) ^ P.oldOrder n * ‖LogM (U' z b.1 b.2 : Mat)‖ ≤ (C.L : ℝ) ^ P.oldOrder n * (2 * ‖(U' z b.1 b.2 : Mat) - 1‖) := mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans hpow)
      have h₇ : (C.L : ℝ) ^ P.oldOrder n * ‖(U' z b.1 b.2 : Mat) - 1‖ < a₁ / 2 := h₁.trans_le (min_le_right _ _)
      linarith only [h₆, h₇]
  -- the source in the gauge
  have hsrc : AnalyticAt ℂ (fun z ↦ h𝒳.pairSource 𝔟 hL θ θ₁ (U' z) (J' z) μ x) z₀ := by
    obtain ⟨x', hx'⟩ : ∃ x' : Site (SequenceAverages.N0 outerSeq[h𝒳, hL, 𝔟].toSeqDom), x' = x.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0 := ⟨_, rfl⟩
    have hxx' : x'.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm = x := by rw [hx', Site.cast_cast, Site.cast_rfl]
    -- the map from the data at one bond
    obtain ⟨T, hT⟩ : ∃ T : 𝓔 → LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom → Mat →ₗ[ℂ] Mat, ∀ z c Z, T z c Z = QseqStar outerSeq[h𝒳, hL, 𝔟].toSeqDom (fun _ ↦ True) logM ((U' z).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) (Pi.single c Z) μ x' :=
      ⟨fun z c ↦ LinearMap.proj x' ∘ₗ LinearMap.proj μ ∘ₗ QseqStar outerSeq[h𝒳, hL, 𝔟].toSeqDom (fun _ ↦ True) logM ((U' z).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) ∘ₗ LinearMap.single ℂ (fun _ ↦ Mat) c, fun _ _ _ ↦ rfl⟩
    obtain ⟨ν, hν⟩ : ∃ ν : 𝓔 → LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom → Mat, ∀ z c, ν z c = (θ₁ (DomainSeq.lbondCentre _ c) : ℂ) • h𝒳.pairLiftData 𝔟 hL (U' z) c := ⟨_, fun _ _ ↦ rfl⟩
    have hsum (z : 𝓔) : QseqStar outerSeq[h𝒳, hL, 𝔟].toSeqDom (fun _ ↦ True) logM ((U' z).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) (ν z) μ x' = ∑ c, T z c (ν z c) := by
      conv_lhs => rw [← Finset.univ_sum_single (ν z)]
      rw [map_sum, Finset.sum_apply, Finset.sum_apply]
      exact Finset.sum_congr rfl fun c _ ↦ (hT z c (ν z c)).symm
    have hterm (c : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom) : AnalyticAt ℂ (fun z ↦ T z c (ν z c)) z₀ := by
      by_cases hc : c ∈ ℓ.liftBonds P 𝒳 𝔟.eMc outerSeq[h𝒳, hL, 𝔟]
      swap
      · refine (analyticAt_const (v := (0 : Mat))).congr (.of_forall fun z ↦ ?_)
        have h₁ : ν z c = 0 := by rw [hν, pairLiftData, Set.indicator_of_notMem hc, smul_zero]
        beta_reduce
        rw [h₁, map_zero]
      by_cases hxB : (SeqDom.ef _ x', μ) ∈ SeqDom.Bc _ c.1.1 c.1.2.1 c.1.2.2
      swap
      · refine (analyticAt_const (v := (0 : Mat))).congr (.of_forall fun z ↦ ?_)
        beta_reduce
        rw [hT]
        refine (QseqStar_apply_eq_zero fun c' hc' hxc' ↦ ?_).symm
        by_cases hcc : c' = c
        · exact hxB (hcc ▸ hxc')
        · exact hc' (Pi.single_eq_of_ne hcc _)
      have hxc : x ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) := by
        have h₁ : x'.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm ∈ C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c) := (mem_bondCells_of_mem_Bc hxB).1
        rwa [hxx'] at h₁
      obtain ⟨A, hA₁⟩ : ∃ A : Form1 N C.size, ∀ b ∈ bondsIn (C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)), U' z₀ b.1 b.2 = expMul (C.spacing 0 : ℂ) A 1 b.1 b.2 ∧ C.spacing (P.oldOrder n) * ‖A b.1 b.2‖ ≤ a := hA' c hc hxc
      have hbB {i : Fin 4} {y : Site (SequenceAverages.N0 outerSeq[h𝒳, hL, 𝔟].toSeqDom)} (hy : (SeqDom.ef _ y, i) ∈ SeqDom.Bc _ c.1.1 c.1.2.1 c.1.2.2) :
          (i, y.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm) ∈ bondsIn (C.bondCells c.2.1 (c.1.2.2, DomainSeq.lbondSite _ c)) := mem_bondsIn.2 (mem_bondCells_of_mem_Bc hy)
      have hset : IsBondLiftSetting G a₂ 1 (Form1.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0 ((C.spacing 0 : ℂ) • A)) c := by
        refine .of_one ha₂.le fun i y hy hy' ↦ ?_
        rw [SFBounds.ef_add_unit] at hy'
        refine le_trans (le_of_eq ?_) ((hA₁ _ (hbB ⟨hy, hy'⟩)).2.trans haa₂)
        have hL' : (C.L : ℝ) ^ c.1.1 * C.spacing 0 = C.spacing (P.oldOrder n) := by
          rw [show c.1.1 = P.oldOrder n from hc.1]
          exact hspow.symm
        rw [Form1.cast_apply_eq, Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg hspos.le, ← mul_assoc, ← hL']
        rfl
      obtain ⟨hI, hQ⟩ := hlift outerSeq[h𝒳, hL, 𝔟].toSeqDom hCL hmT (W := fun z ↦ (U' z).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) (p₀ := z₀) (U := 1) (X := Form1.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0 ((C.spacing 0 : ℂ) • A)) (c := c) hset
        (fun i y hy ↦ by
          rw [Config.cast_apply_eq, (hA₁ _ (hbB hy)).1, expMul, AverageHolo.moveC, Form1.cast_apply_eq, Pi.smul_apply, Pi.smul_apply, smul_smul]
          rfl)
        (fun i y hy ↦ by
          obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 (hbB hy)
          simp only [Config.cast_apply_eq]
          exact hU'a (i, _) (mem_bondsIn.2 ⟨hcells hc hxc h₁ (hself _), hcells hc hxc h₂ (hself _)⟩))
      have hTa : AnalyticAt ℂ (fun z ↦ LinearMap.toContinuousLinearMap (T z c)) z₀ := by
        refine analyticAt_toContinuousLinearMap_iff.2 fun Z ↦ ?_
        simp only [hT]
        have h₁ : AnalyticAt ℂ (fun z ↦ QseqStar outerSeq[h𝒳, hL, 𝔟].toSeqDom (fun _ ↦ True) logM ((U' z).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) (Pi.single c Z)) z₀ :=
          WalkFamilies.QseqStar_analyticAt (fun z ↦ (U' z).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) (Pi.single c Z) fun c' hc' A' ↦ by
            obtain rfl : c' = c := by_contra fun hcc ↦ hc' (Pi.single_eq_of_ne hcc _)
            exact hQ A'
        exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h₁ μ) x'
      have hνa : AnalyticAt ℂ (fun z ↦ ν z c) z₀ := by
        simp only [hν, pairLiftData, Set.indicator_of_mem hc]
        refine (analyticAt_bondLiftAdjoint 𝔟.hG hI fun i y hy ↦ ?_).fun_const_smul (c := (θ₁ (DomainSeq.lbondCentre _ c) : ℂ))
        simp only [Form1.cast_apply_eq]
        refine analyticAt_current_of_bondsIn (X := siteNbhd {x} (C.L ^ 𝔟.eMc * C.L ^ P.oldOrder n)) (C.spacing 0 : ℂ) 𝔟.hG hU'a (b := (i, y.cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0.symm)) (innerBondsIn_mono ?_ (mk_mem_innerBondsIn_siteNbhd (mem_singleton_self _) i))
        exact hcells hc hxc (mem_bondsIn.1 (hbB hy)).1
      exact hTa.clm_apply hνa
    refine AnalyticAt.congr (f := fun z ↦ (θ x : ℂ) • J' z μ x + (1 - θ x : ℂ) • ∑ c, T z c (ν z c)) ((hJ'a.fun_const_smul (c := (θ x : ℂ))).add ((Finset.analyticAt_fun_sum _ fun c _ ↦ hterm c).fun_const_smul (c := (1 - θ x : ℂ)))) (.of_forall fun z ↦ ?_)
    beta_reduce
    rw [← hsum z, pairSource, Form1.cast_apply_eq, cutSource, ← hx', Form1.cast_apply_eq, hxx']
    exact congrArg (fun m : LBond outerSeq[h𝒳, hL, 𝔟].toSeqDom → Mat ↦ (θ x : ℂ) • J' z μ x + (1 - θ x : ℂ) • QseqStar outerSeq[h𝒳, hL, 𝔟].toSeqDom (fun _ ↦ True) logM ((U' z).cast outerSeq[h𝒳, hL, 𝔟].size_eq_N0) m μ x') (funext fun c ↦ hν z c)
  refine AnalyticAt.congr (f := fun z ↦ Ad (v x) (h𝒳.pairSource 𝔟 hL θ θ₁ (U' z) (J' z) μ x)) ?_ ?_
  · simp only [Ad]
    exact (analyticAt_const.fun_mul hsrc).fun_mul analyticAt_const
  · filter_upwards [hcharts] with z hz
    rw [← pairSource_gauge_apply he (fun y hy ↦ (hv y hy).1) hz, hUU', hJJ']

end Label.AreSmallOld

end CoreLean.WilsonLoop

end
