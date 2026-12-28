module

public import CoreLean.MW2e10
public import CoreLean.MW4c1a
public import CoreLean.US2b

@[expose] public section

/-! # `lem:unit-second-entry`, US3a: the bound of a term `Δ^{(2)}_κ` on sources

BALABAN_CORE.tex, proof of `lem:unit-second-entry`, "The second-order form on sources": the proof of
`lem:minimiser-walks`(iv) uses the field `A` only through `‖A‖_{∞,𝖡_c}`, which for a source is at most `max_{y'}[A]_{y'}`
over the points whose blocks meet `𝖡_c`; with `a_ca_c^{-3} ≤ L²a_j^{-2}` (here `a_ca_{j(y)}² ≤ L³a_{j(c₋)}³`,
`scale_ratio_le` with `y' = y`) in the place of `a_ca_{j(y')}a_c^{-3} ≤ L³a_j^{-1}`, the bound of a term holds with the
source norm of the input and the exponent `-2`. `term_chain_src` is `term_chain` with `Σ_{y'}[A]_{y'}` in the place of
`Σ_{y'}a_{j(y')}N_{y'}(A)`; `delta_term_blk_src` is `delta_term_blk_le2` with the pointwise bound `blk_source_le` in the
place of `val_le_field`.
* `term_chain_src`, `delta_term_blk_src`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds Transports SmallFieldBlocks
  AxialStraightLattice

section Chain

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- **The chain of a term of `Δ^{(2)}_κ`, with the input measured by the source norm.** -/
lemma term_chain_src (ω : RWalk hD RW) (c : SequenceIndex.LBond S) (y : Bp S) {δ Bc C1 D1 D2 : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 4) (hBc : 0 ≤ Bc)
    (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) (Rm near : Finset (Bp S)) (Nf : Bp S → ℝ) (hN : ∀ y', 0 ≤ Nf y')
    (w : ℝ) (hw : w ≤ Bc * ∑ y3 ∈ Rm, Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ))
    (hc1 : ∑ y3 ∈ Rm, Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) ≤ C1)
    (hd1 : S.dF y.1 (cm c) ≤ D1) (hd2 : ∀ y' ∈ near, S.dF y.1 y'.1 ≤ D2)
    (hsc : c.scale ≤ S.toDomSeq.sc (cm c) + 1) (hsy : S.toDomSeq.sc y.1 ≤ S.toDomSeq.sc (cm c) + 1) :
    c.ac * w * ∑ y' ∈ near, Nf y' ≤
      Bc * (S.L : ℝ) ^ 6 * C1 * Real.exp ((2 * D1 + D2) / 4) * vectorBlockSpacing S y.1 ^ (-2 : ℤ) *
        ∑ y' ∈ near, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y' := by
  set k := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) with hkdef
  set vcm := vectorBlockSpacing S (cm c)
  set vy := vectorBlockSpacing S y.1
  have hvcm : 0 < vcm := vectorBlockSpacing_pos S _
  have hvy : 0 < vy := vectorBlockSpacing_pos S _
  have hac := c.ac_pos
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  set E0 := Real.exp ((2 * D1 + D2) / 4)
  -- the bound of one pair `(y'', y')`
  have key : ∀ y3 ∈ Rm, ∀ y' ∈ near,
      c.ac * (Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) *
          Nf y' ≤
        (S.L : ℝ) ^ 6 * E0 * vy ^ (-2 : ℤ) * (Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) *
          (Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y')) := by
    intro y3 _ y' hy'
    have hv3 := vbs_inv_cube_le (S := S) (cm c) y3.1
    have hD := dF_le_dist ω (cm c) y3.1
    have hDh : ω.double.dist y.1 y'.1 ≤ 2 * D1 + 2 * ω.dist (cm c) y3.1 + D2 := by
      have h1 := RWalk.double_dist_le ω y.1 y'.1 y3.1
      have h2 := RWalk.dist_le_dF_add ω y.1 (cm c) y3.1
      have h3 := hd2 y' hy'
      linarith
    have hch := exp_chain (k := k) hδ hδ1 hk (S.dF_nonneg (cm c) y3.1) hD hDh hD1 hD2
    have hsr := scale_ratio_le c y.1 y.1 hsc hsy hsy
    have hratio : c.ac * vcm ^ (-3 : ℤ) ≤ (S.L : ℝ) ^ 3 * vy ^ (-2 : ℤ) := by
      rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
      have hvy0 := hvy.ne'
      have hvcm0 := hvcm.ne'
      calc c.ac * (vcm ^ 3)⁻¹
          = (c.ac * vy * vy) * ((vcm ^ 3)⁻¹ * (vy ^ 2)⁻¹) := by field_simp
        _ ≤ ((S.L : ℝ) ^ 3 * vcm ^ 3) * ((vcm ^ 3)⁻¹ * (vy ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hsr (by positivity)
        _ = (S.L : ℝ) ^ 3 * (vy ^ 2)⁻¹ := by field_simp
    have he0 : 0 ≤ Real.exp (-(δ * ω.dist (cm c) y3.1)) := (Real.exp_pos _).le
    have hN' := hN y'
    have hvz : 0 ≤ vcm ^ (-3 : ℤ) := (zpow_pos hvcm _).le
    have hVN : 0 ≤ Nf y' := hN'
    calc c.ac * (Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) *
          Nf y'
        ≤ c.ac * (Real.exp (-(δ * ω.dist (cm c) y3.1)) *
            ((S.L : ℝ) ^ 3 * vcm ^ (-3 : ℤ) * Real.exp (3 * k * S.dF (cm c) y3.1))) *
            Nf y' :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv3 he0) hac.le) hVN
      _ = (S.L : ℝ) ^ 3 * (Real.exp (-(δ * ω.dist (cm c) y3.1)) * Real.exp (3 * k * S.dF (cm c) y3.1)) *
            (c.ac * vcm ^ (-3 : ℤ)) * Nf y' := by ring
      _ ≤ (S.L : ℝ) ^ 3 * (Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) * E0 *
            Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1))) * ((S.L : ℝ) ^ 3 * vy ^ (-2 : ℤ)) * Nf y' := by
          have h0 : 0 ≤ c.ac * vcm ^ (-3 : ℤ) := mul_nonneg hac.le hvz
          have h1 : 0 ≤ Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) * E0 *
              Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) := by positivity
          have hm := mul_le_mul hch hratio h0 h1
          have hL3 : (0 : ℝ) ≤ (S.L : ℝ) ^ 3 := by positivity
          calc (S.L : ℝ) ^ 3 * (Real.exp (-(δ * ω.dist (cm c) y3.1)) * Real.exp (3 * k * S.dF (cm c) y3.1)) *
                (c.ac * vcm ^ (-3 : ℤ)) * Nf y'
              = (S.L : ℝ) ^ 3 * ((Real.exp (-(δ * ω.dist (cm c) y3.1)) * Real.exp (3 * k * S.dF (cm c) y3.1)) *
                (c.ac * vcm ^ (-3 : ℤ))) * Nf y' := by ring
            _ ≤ (S.L : ℝ) ^ 3 * ((Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) * E0 *
                Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1))) * ((S.L : ℝ) ^ 3 * vy ^ (-2 : ℤ))) * Nf y' :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hL3) hN'
            _ = _ := by ring
      _ = _ := by ring
  -- the sums
  have hsum0 : 0 ≤ ∑ y' ∈ near, Nf y' := Finset.sum_nonneg fun y' _ => hN y'
  have hE : 0 ≤ ∑ y3 ∈ Rm, Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ) :=
    Finset.sum_nonneg fun y3 _ => mul_nonneg (Real.exp_pos _).le (zpow_pos (vectorBlockSpacing_pos S _) _).le
  have hsumh0 : 0 ≤ ∑ y' ∈ near, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y' :=
    Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hN y')
  have hvy1 : 0 ≤ vy ^ (-2 : ℤ) := (zpow_pos hvy _).le
  calc c.ac * w * ∑ y' ∈ near, Nf y'
      ≤ c.ac * (Bc * ∑ y3 ∈ Rm, Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) *
          ∑ y' ∈ near, Nf y' := by gcongr
    _ = Bc * (c.ac * ((∑ y3 ∈ Rm, Real.exp (-(δ * ω.dist (cm c) y3.1)) * vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) *
          ∑ y' ∈ near, Nf y')) := by ring
    _ = Bc * ∑ y3 ∈ Rm, ∑ y' ∈ near, c.ac * (Real.exp (-(δ * ω.dist (cm c) y3.1)) *
          vectorBlockSpacing S y3.1 ^ (-3 : ℤ)) * Nf y' := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine congrArg (Bc * ·) (Finset.sum_congr rfl fun y3 _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y' _ => by ring
    _ ≤ Bc * ∑ y3 ∈ Rm, ∑ y' ∈ near, (S.L : ℝ) ^ 6 * E0 * vy ^ (-2 : ℤ) *
          (Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) *
            (Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y')) := by
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun y3 hy3 => Finset.sum_le_sum fun y' hy' => key y3 hy3 y' hy') hBc
    _ = Bc * (S.L : ℝ) ^ 6 * E0 * vy ^ (-2 : ℤ) *
          ((∑ y3 ∈ Rm, Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1))) *
            ∑ y' ∈ near, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y') := by
        rw [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y3 _ => Finset.sum_congr rfl fun y' _ => by ring
    _ ≤ Bc * (S.L : ℝ) ^ 6 * E0 * vy ^ (-2 : ℤ) *
          (C1 * ∑ y' ∈ near, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y') := by
        gcongr
    _ = _ := by ring

end Chain

section Term

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {RW : ℕ}

local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)

open Classical in
/-- **The bound of a term `Δ^{(2)}_κ` on sources** at a quadruple admissible for `𝔔_X` on the walk of `𝒯_κ`. -/
theorem delta_term_blk_src (hD : GridDirichlet S hM hR ΩD) (hLT : 10 < S.L ^ S.mT) (hM3 : 3 ≤ S.mM)
    (hRM : 64 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {G : GaugeGroup N} {cC2 KC2 : ℝ} (hKC2 : 0 ≤ KC2) (hC2 : C2Small G S cC2 KC2)
    {ccube cE γ β : ℝ} {RX : ℕ} (hcE : cE ≤ cC2) (hFr : FrameProviderD G hD ccube)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hγ : 0 ≤ γ)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hk : 3 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 4)
    (hr1 : (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (ω : RWalk hD RW) (hlast : ω.last.2 = 0) (hfirst : ω.first.2 = 0 ∨ ω.first.2 = RX)
    {bT : ℝ} (hbT : 0 ≤ bT)
    (K : (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ]
      (SequenceIndex.LBond S → Matrix (Fin N) (Fin N) ℂ))
    (Φ : Quad S N) (hvan : ∀ c, cm c ∉ enl ω.first.1 0 → K (Φ.K, Φ.ψ, Φ.p) c = 0)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) G ccube cE RX γ β) ω.X Φ)
    (hbound : ∀ (y : Bp S), y.1 ∈ enl ω.first.1 (ω.first.2 + 4) →
      (dataKind (N := N) S).blk Φ.U (K (Φ.K, Φ.ψ, Φ.p)) y ≤ bT * vectorBlockSpacing S y.1 ^ (0 : ℤ) *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl ω.last.1 (ω.last.2 + 4)),
          Real.exp (-(δ * ω.dist y.1 y'.1)) * (divKind (N := N) (S := S) β).blk Φ.U (Φ.K, Φ.ψ, Φ.p) y')
    (A : Form1 N (SequenceAverages.N0 S)) (y : Bp S) :
    (sourceKind1 (N := N) (S := S)).blk Φ.U (delta2w Φ.U (K (Φ.K, Φ.ψ, Φ.p)) A) y ≤
      48 * N * KC2 * (bT * cse S * γ * (S.L : ℝ) ^ 6 * (S.toContSeq).c1 (1 / 4) δ *
        Real.exp ((2 * (2 + 16 * (S.L : ℝ)) + (4 + 16 * (S.L : ℝ))) / 4)) *
        vectorBlockSpacing S y.1 ^ (-2 : ℤ) *
        ∑ y' ∈ Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl ω.first.1 (ω.first.2 + 4)),
          Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * (sourceKind1 (N := N) (S := S)).blk Φ.U A y' := by
  set w := K (Φ.K, Φ.ψ, Φ.p) with hw
  set q0 := ω.first.1 with hq0def
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith
  have hRM18 : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith
  have hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM := by exact_mod_cast hRM2
  have hRMn' : S.L ≤ S.R * S.L ^ S.mM := by omega
  have hR1 : 1 ≤ S.R * S.L ^ S.mM := le_trans (Nat.one_le_iff_ne_zero.2 S.Lpos.ne') hRMn'
  -- admissibility at the first and last cubes
  have hΦ0 := ω.adm_cube hadm ω.first_mem
  have hq0 : (toDomainsDirichlet S hM hR hD).InD q0 := (ω.mem _ ω.first_mem).1
  have hΦm : Φ ∈ QXT (hM := hM) (hR := hR) G ccube cE RX γ β ω.last.1 0 := by
    have := ω.adm_cube hadm ω.last_mem
    rwa [hlast] at this
  have hqm : (toDomainsDirichlet S hM hR hD).InD ω.last.1 := (ω.mem _ ω.last_mem).1
  obtain ⟨hsm, hvx⟩ := qxt_last hΦm
  have hsec : ∀ y3 : Bp S, y3.1 ∈ enl ω.last.1 (ω.last.2 + 4) →
      (divKind (N := N) (S := S) β).blk Φ.U (Φ.K, Φ.ψ, Φ.p) y3 ≤
        cse S * γ * vectorBlockSpacing S y3.1 ^ (-3 : ℤ) := fun y3 hy3 =>
    second_entry_last2 hD hLT hM3 hβ0 hβ1 hγ hFr hqm hsm hvx y3 (by rw [hlast] at hy3; exact hy3)
  -- the smallness at the first cube
  obtain ⟨α, α₁, hα, hα₁, hαs, U0, B, hUB, hSW⟩ := qxt_first_small hfirst hΦ0
  have hcm : ∀ c, w c ≠ 0 → cm c ∈ enl q0 0 := fun c hc => by
    by_contra h
    exact hc (hvan c h)
  have hscale : ∀ c, w c ≠ 0 → c.scale ≤ (q0.1 : ℕ) + 1 := fun c hc =>
    layer_scale_cube hD hM3 hRM2 hq0 c (by norm_num) (hcm c hc)
  have hregion : ∀ c, w c ≠ 0 → ∀ x, RelativeAverage.Rg (hS S) c.scale c.1.2.2 0 x →
      img (hS S) (layerChartBase S c 0) 0 x ∈ enl q0 9 := fun c hc x hx => by
    apply enl_mono q0 (by norm_num : 1 ≤ 9)
    apply enl_succ_of_dinf hM3 (hcm c hc)
    refine (layer_region_dinf c x hx).trans ?_
    have := hscale c hc
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by norm_num)
  have hC2c := fun c (hc : w c ≠ 0) =>
    hC2 hα hα₁ (le_trans hαs.le hcE) hSW Φ.U hUB c (hscale c hc) (hregion c hc)
  -- the input on the supports
  set near : SequenceIndex.LBond S → Finset (Bp S) := fun c =>
    Finset.univ.filter (fun y' : Bp S => ∃ b ∈ layerAverageSupport S c, bcB S b.1 = y') with hnear
  set Nf : Bp S → ℝ := fun y' => (sourceKind1 (N := N) (S := S)).blk Φ.U A y' with hNfdef
  have hNf : ∀ y', 0 ≤ Nf y' := fun y' => (sourceKind1_isBlockNorm (N := N) (S := S)).nonneg _ _ _
  set m : SequenceIndex.LBond S → ℝ := fun c => ∑ y' ∈ near c, Nf y' with hmdef
  have hm0 : ∀ c, 0 ≤ m c := fun c => Finset.sum_nonneg fun y' _ => hNf y'
  have hAm : ∀ c, ∀ b ∈ layerAverageSupport S c, ‖A b.2 b.1‖ ≤ m c := by
    intro c b hb
    have h1 : ‖A b.2 b.1‖ ≤ ‖fun i => A i b.1‖ := norm_le_pi_norm (fun i => A i b.1) b.2
    have h2 : ‖fun i => A i b.1‖ ≤ Nf (bcB S b.1) := blk_source_le Φ.U 0 A (bcB S b.1) (mem_blockOf_bcB b.1)
    have h4 : Nf (bcB S b.1) ≤ m c :=
      Finset.single_le_sum (f := fun y' => Nf y') (fun y' _ => hNf y')
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, b, hb, rfl⟩)
    linarith
  -- the constants
  set D1 : ℝ := 2 + 16 * (S.L : ℝ) with hD1def
  set D2 : ℝ := 4 + 16 * (S.L : ℝ) with hD2def
  set C1 := (S.toContSeq).c1 (1 / 4) δ with hC1def
  have hC1 : 0 ≤ C1 := le_trans zero_le_one (c1_ge_one' S (by norm_num) hδ)
  set Rm := Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl ω.last.1 (ω.last.2 + 4)) with hRmdef
  set R0 := Finset.univ.filter (fun y' : Bp S => y'.1 ∈ enl ω.first.1 (ω.first.2 + 4)) with hR0def
  have hvy1 : 0 ≤ vectorBlockSpacing S y.1 ^ (-2 : ℤ) := (zpow_pos (vectorBlockSpacing_pos S _) _).le
  have hsum0 : 0 ≤ ∑ y' ∈ R0, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y' :=
    Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hNf y')
  have hBc : 0 ≤ bT * cse S * γ := mul_nonneg (mul_nonneg hbT (cse_nonneg S)) hγ
  set M := bT * cse S * γ * (S.L : ℝ) ^ 6 * C1 * Real.exp ((2 * D1 + D2) / 4) *
    vectorBlockSpacing S y.1 ^ (-2 : ℤ) * ∑ y' ∈ R0, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y' with hMdef
  have hM0 : 0 ≤ M := by
    have : 0 ≤ bT * cse S * γ * (S.L : ℝ) ^ 6 * C1 * Real.exp ((2 * D1 + D2) / 4) := by positivity
    exact mul_nonneg (mul_nonneg this hvy1) hsum0
  -- the entries
  have hentry : ∀ i, ∀ x ∈ blockOf y, ‖delta2w Φ.U w A i x‖ ≤ 48 * N * KC2 * M := by
    intro i x hx
    refine delta2w_entry_le hRMn Φ.U w (fun c hc => (hC2c c hc).1) A i x hKC2 hM0 m
      (fun c Z hc => (hC2c c hc).2 A i x Z (m c) (hm0 c) (hAm c)) ?_
    intro c hxc
    by_cases hc : w c = 0
    · rw [hc, norm_zero, mul_zero, zero_mul]
      exact hM0
    have hcm0 := hcm c hc
    have hwc := data_term_le hRMn' ω hbT (Φ := Φ) K hbound hsec c (enl_mono q0 (by omega) hcm0)
    have hcmB : cm c ∈ detB S.toDomSeq := by
      have h := (layerInitialCenter c).2
      rw [layerInitialCenter_val S hRMn' c] at h
      exact h
    have hc1 : ∑ y3 ∈ Rm, Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) ≤ C1 := by
      calc ∑ y3 ∈ Rm, Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1))
          ≤ ∑ y3 : Bp S, Real.exp (-(1 / 4 * δ * S.dF (cm c) y3.1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => (Real.exp_pos _).le)
        _ = ∑ z ∈ detB S.toDomSeq, Real.exp (-(1 / 4 * δ * S.dF (cm c) z)) :=
            Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-(1 / 4 * δ * S.dF (cm c) z)))
        _ ≤ C1 := S.summation_fine (by norm_num) hδ hr1 hcmB
    -- the distances
    have hxXc : x ∈ SFBounds.Xc S c.scale (cm c) c.1.2.2 := supp_mem_Xc c hxc
    have hcmXc : cm c ∈ SFBounds.Xc S c.scale (cm c) c.1.2.2 := initialFine_mem_Xc c
    have hXc : ∀ z z', z ∈ SFBounds.Xc S c.scale (cm c) c.1.2.2 → z' ∈ SFBounds.Xc S c.scale (cm c) c.1.2.2 →
        S.dF z z' ≤ 16 * S.L := fun z z' hz hz' =>
      SFBounds.Xc_dF S hRM18 hR1 (BlockFormDirichlet.LayerBump.rowIndex_mem S c) hz hz'
    have hyx := dF_block_le y hx
    have hd1 : S.dF y.1 (cm c) ≤ D1 := by
      have := S.dF_triangle y.1 x (cm c)
      have := hXc x (cm c) hxXc hcmXc
      linarith
    have hnear : ∀ y' ∈ near c, ∃ b ∈ layerAverageSupport S c, bcB S b.1 = y' := fun y' hy' =>
      (Finset.mem_filter.1 hy').2
    have hd2 : ∀ y' ∈ near c, S.dF y.1 y'.1 ≤ D2 := by
      intro y' hy'
      obtain ⟨b, hb, rfl⟩ := hnear y' hy'
      have h1 := S.dF_triangle y.1 x (bcB S b.1).1
      have h2 := S.dF_triangle x b.1 (bcB S b.1).1
      have h3 := hXc x b.1 hxXc (supp_mem_Xc c hb)
      have h4 : S.dF b.1 (bcB S b.1).1 ≤ 2 := SFBounds.dF_bc_le S b.1
      linarith
    have hsc : c.scale ≤ S.toDomSeq.sc (cm c) + 1 := (layer_scale hRM2 c).2
    have hRMD : D2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by linarith
    have hsy : S.toDomSeq.sc y.1 ≤ S.toDomSeq.sc (cm c) + 1 := by
      apply sc_le_succ_of_dF
      rw [S.dF_comm]
      linarith
    have hsy' : ∀ y' ∈ near c, S.toDomSeq.sc y'.1 ≤ S.toDomSeq.sc (cm c) + 1 := by
      intro y' hy'
      obtain ⟨b, hb, rfl⟩ := hnear y' hy'
      apply sc_le_succ_of_dF
      have h1 := S.dF_triangle (cm c) b.1 (bcB S b.1).1
      have h3 := hXc (cm c) b.1 hcmXc (supp_mem_Xc c hb)
      have h4 : S.dF b.1 (bcB S b.1).1 ≤ 2 := SFBounds.dF_bc_le S b.1
      linarith
    have hch := term_chain_src ω c y hδ hδ1 hk hBc (by positivity) (by positivity) Rm (near c) Nf hNf
      ‖w c‖ hwc hc1 hd1 hd2 hsc hsy
    have hsub : near c ⊆ R0 := fun y' hy' => by
      obtain ⟨b, hb, rfl⟩ := hnear y' hy'
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        enl_mono q0 (by omega) (bcB_supp_enl hD hM3 hq0 c hcm0 (hscale c hc) hb)⟩
    have hsum : ∑ y' ∈ near c, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y' ≤
        ∑ y' ∈ R0, Real.exp (-(δ / 4 * ω.double.dist y.1 y'.1)) * Nf y' :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (Real.exp_pos _).le (hNf _))
    have hcoef : 0 ≤ bT * cse S * γ * (S.L : ℝ) ^ 6 * C1 * Real.exp ((2 * D1 + D2) / 4) *
        vectorBlockSpacing S y.1 ^ (-2 : ℤ) := mul_nonneg (by positivity) hvy1
    exact hch.trans (mul_le_mul_of_nonneg_left hsum hcoef)
  -- the block norm
  have hR : 0 ≤ 48 * (N : ℝ) * KC2 * M := by positivity
  show sSup {t | ∃ x ∈ blockOf y, t = ‖fun i => (delta2w Φ.U w A) i x‖} ≤ _
  refine Real.sSup_le ?_ (by
    have : 0 ≤ 48 * (N : ℝ) * KC2 * (bT * cse S * γ * (S.L : ℝ) ^ 6 * C1 * Real.exp ((2 * D1 + D2) / 4)) := by
      positivity
    exact mul_nonneg (mul_nonneg this hvy1) hsum0)
  rintro t ⟨x, hx, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (by
    have : 0 ≤ 48 * (N : ℝ) * KC2 * (bT * cse S * γ * (S.L : ℝ) ^ 6 * C1 * Real.exp ((2 * D1 + D2) / 4)) := by
      positivity
    exact mul_nonneg (mul_nonneg this hvy1) hsum0)).2 fun i => (hentry i x hx).trans (le_of_eq ?_)
  rw [hMdef]
  ring

end Term

end WalkFamilies
end CoreLean

end
