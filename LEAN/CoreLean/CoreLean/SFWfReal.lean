/-
`lem:block-average-transports` for real data: the transports `W(y, x)` of the block averages lie in `G` when the
levels take values in `G` on the regions and have small plaquettes there (`block_transports_mem_G_region`, from
`trans_mem_G`, `trans_local`, `rg_end_img`, as `block_transports_mem_Gc_region`), and hence `W_𝐔(y, x) ∈ G` at
`𝐔 = e^{iX}` for a regular field `X` with values in `𝔤` (`Wf_mem_G`). This is the input of the positivity in
`thm:small-field`(i): the transports are unitary.
-/
import CoreLean.SFCovDischarge

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RelativeAverage

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  AxialStraightLattice BoxGeometry StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

set_option maxHeartbeats 1600000 in
/-- **`lem:block-average-transports` for real data**: if on the bonds of the box of every bond of the region the level
`V_l` agrees with a field `U'` with values in `G` whose plaquettes in the box are small, then `W(y, ·) ∈ G` on the
region. -/
theorem block_transports_mem_G_region (G : GaugeGroup N) (hG : IsClosed G.mats) (h : ℕ) (μ : Fin 4) :
    ∃ c : ℝ, 0 < c ∧ ∀ (nl : ℕ) (nn : ℕ → ℕ) [∀ l, NeZero (nn l)],
      (∀ l, 4 * h + 4 ≤ nn l) → ∀ (base : ∀ l, Site (nn l)) (V : ∀ l, Config N (nn l)) (a₀ : ℕ → ℝ),
      (∀ l, l < nl → ∀ x, Lat (Lz h) (l + 1) x → Rg h nl μ (l + 1) x →
        Rg h nl μ (l + 1) (x + Lz h ^ (l + 1) • Pi.single μ 1) →
        ∃ U' : Config N (nn l), IsGField G U' ∧ (∀ ν z, BoxBond (img h (base l) l x) h μ ν z → U' ν z = V l ν z) ∧
          ∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h μ μ)) μ' ν' z →
            hs (((plaq U' μ' ν' z : GLN) : Mat) - 1) ≤ a₀ l) →
      (∀ l, l < nl → 0 ≤ a₀ l ∧ a₀ l ≤ c) →
      ∀ l, l ≤ nl → ∀ y, Lat (Lz h) l y → Rg h nl μ l y → ∀ p : Fin l → Pts h,
        WB h nn base V l y p ∈ G.carrier := by
  obtain ⟨c, hc, htr⟩ := trans_mem_G G hG h μ
  refine ⟨c, hc, ?_⟩
  intro nl nn _ hn base V a₀ hdat ha l
  induction l with
  | zero => intro _ y _ _ p; simp only [WB]; exact one_mem _
  | succ l ih =>
    intro hl y hy hR p
    have hll : l < nl := by omega
    have hn2 : 4 * h + 2 ≤ nn l := by have := hn l; omega
    obtain ⟨ha0, ha0c⟩ := ha l hll
    obtain ⟨x', b, hx', r0, r1, hb⟩ := rg_end_img (base l) hl hy hR
    obtain ⟨U', hU'G, hU'V, hpl⟩ := hdat l hll x' hx' r0 r1
    set z₀ := ofs (img h (base l) l x') (endW h μ b)
    have ht : ∀ xx, trans (V l) z₀ h xx = trans U' z₀ h xx :=
      trans_local hn2 fun ν z h1 h2 => (hU'V ν z (boxBond_of_end hn2 b h1 h2)).symm
    have hstep : trans (V l) z₀ h (p 0) ∈ G.carrier := by
      rw [ht]
      exact htr U' hU'G (hn l) (img h (base l) l x') (a₀ l) ha0 ha0c hpl b (p 0)
    have hWdef : WB h nn base V (l + 1) y p =
        trans (V l) z₀ h (p 0) * WB h nn base V l (y + Lz h ^ l • offP h (p 0)) (Fin.tail p) := by
      simp only [WB, hb]
    rw [hWdef]
    exact G.carrier.mul_mem hstep (ih hll.le (y + Lz h ^ l • offP h (p 0)) (lat_add_smul (lat_succ_le hy) _)
      (rg_site hR (p 0)) (Fin.tail p))

end RelativeAverage

namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  PartitionUnity RegularAverages AxialStraightLattice BoxGeometry ConcretePairing LatticeKappa LatticePaths NormedSpace

variable (S : SeqDom) {N : ℕ}

set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

set_option maxHeartbeats 8000000 in
/-- **`W_𝐔(y, x) ∈ G` for a real small field**: there is `c > 0` such that for a regular field `X` with values in `𝔤`
and `α₁L < c`, the transports of the block averages at `𝐔 = e^{iX}` lie in `G`, hence are unitary
(`levels_real_G`, `levels_expX`, `block_transports_mem_G_region`). -/
theorem Wf_mem_G (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁)
      (hXr : ∀ μ x, X μ x ∈ G.lie) (hαc : α₁ * S.L < c),
      ∀ y ∈ detB S.toDomSeq, ∀ x, Wf S (cfgX X) y x ∈ G.carrier := by
  classical
  obtain ⟨cG, CG, hcG, hCG, hmem⟩ := RelativeAverage.levels_real_G G hGc h₀ hh₀
  obtain ⟨c1, Ko, hc1, hKo, hlev⟩ := LevelsBridge.levels_expX h₀ G hGc hN hh₀
  obtain ⟨cT, hcT, hT⟩ := RelativeAverage.block_transports_mem_G_region G hGc h₀ 0
  set c := min (min cG (1 / (4 * (CG + 1)))) (min c1 (min (cT / (8 * (Ko + 1))) (1 / (Ko + 1))))
  have hc0 : 0 < c := lt_min (lt_min hcG (by positivity)) (lt_min hc1 (lt_min (by positivity) (by positivity)))
  have hccG : c ≤ cG := (min_le_left _ _).trans (min_le_left _ _)
  have hcCG : c ≤ 1 / (4 * (CG + 1)) := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨c, hc0, ?_⟩
  intro S hSL
  subst hSL
  set h := SequenceAverages.hS S with hhd
  have hh : 1 ≤ h := hh₀
  intro hRM hn X α₁ hX hα0 hXr hαc y hy x
  obtain ⟨hlat, hjk, -⟩ := detB_facts S hy
  set j := jj y
  set base := LevelsBridge.baseOf h S.mT S.k (c0Of S hlat) j
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hLr : Lr = S.L := Lr_hS S
  set b : ℝ := α₁ * S.L * ((S.L : ℝ) ^ j)⁻¹
  set aX : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ := fun ρ z => if ‖X ρ z‖ ≤ b then X ρ z else 0
  set E : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ := fun ρ z => X ρ z - aX ρ z
  set Wfa : (Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ) →
      ∀ l, Config N (MultiscaleAverages.nn h S.mT S.k l) := fun a l =>
    MultiscaleAverages.Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      (AverageHolo.moveC RelativeAverage.oneC (a + E)) l
  have hE0 : ∀ ρ x', Lat (Lz h) 0 x' → RelativeAverage.Rg h j 0 0 x' →
      RelativeAverage.Rg h j 0 0 (x' + Lz h ^ 0 • Pi.single ρ 1) → E ρ (img h (base 0) 0 x') = 0 := by
    intro ρ x' _ h1 h2
    rw [show base 0 = y from baseOf_zero S hlat, img_zero]
    have hb : ‖X ρ (y + fun σ => ((x' σ : ℤ) : ZMod NF))‖ ≤ b := detB_region_field S hRM hy hX hα0 ρ x' h1 h2
    simp only [E, aX]
    rw [if_pos hb, sub_self]
  have hlt : ∀ l, l < j → l < S.k := fun l hl => lt_of_lt_of_le hl hjk
  have hup : ∀ l, l < j → ∀ x', Lat (Lz h) (l + 1) x' →
      MultiscaleAverages.up h S.mT S.k l (img h (base (l + 1)) (l + 1) x') = img h (base l) l x' := fun l hl x' hx' =>
    LevelsBridge.up_img h S.mT S.k base l (hlt l hl)
      (LevelsBridge.base_up h S.mT S.k (c0Of S hlat) j l hl (hlt l hl)) x' hx'
  have hW := hmem j 0 (MultiscaleAverages.nn h S.mT S.k) hn base (fun _ => RelativeAverage.oneC)
    (fun a => LevelsBridge.Bchain h S.mT S.k a) (fun a => LevelsBridge.gchain h S.mT S.k a) Wfa (fun _ => 0) c 0
    (fun _ _ _ => G.carrier.one_mem)
    (fun l hl ρ x' hx' _ _ => ⟨fun μ' ν' z _ => by simp [LevelsBridge.plaq_oneC, RegularAverages.hs_zero'],
      (RelativeAverage.avgM_oneC _ _ _).symm, fun a =>
        ⟨LevelsBridge.mpow_level h S.mT S.k _ (c0Of S hlat) j l hl (hlt l hl) ρ x' hx', by
          show RelativeAverage.relLog RelativeAverage.oneC (LevelsBridge.Bchain h S.mT S.k a l)
            (MultiscaleAverages.up h S.mT S.k l (img h (base (l + 1)) (l + 1) x')) ρ h = _
          rw [hup l hl x' hx']⟩⟩)
    (fun l hl x' hx' _ a => by
      show LevelsBridge.gchain h S.mT S.k a l (MultiscaleAverages.up h S.mT S.k l (img h (base (l + 1)) (l + 1) x')) *
        RelativeAverage.siteFactor RelativeAverage.oneC (LevelsBridge.Bchain h S.mT S.k a l)
          (MultiscaleAverages.up h S.mT S.k l (img h (base (l + 1)) (l + 1) x')) h = _
      rw [hup l hl x' hx'])
    (fun _ _ => rfl)
    (fun a ρ x' hx' h1 h2 => ⟨by
        show AverageHolo.moveC RelativeAverage.oneC (a + E) ρ (img h (base 0) 0 x') =
          AverageHolo.moveC RelativeAverage.oneC a ρ (img h (base 0) 0 x')
        simp only [AverageHolo.moveC, Pi.add_apply, hE0 ρ x' hx' h1 h2, add_zero], rfl⟩)
    (fun l _ => ⟨le_rfl, by simp⟩) hc0 le_rfl hcG.le hccG
    (by
      have h1 : c ≤ 1 / (4 * (CG + 1)) := hcCG
      have h2 : CG * (0 + 2 * c) ≤ CG * (2 * (1 / (4 * (CG + 1)))) := by
        have := mul_le_mul_of_nonneg_left (by linarith : 0 + 2 * c ≤ 2 * (1 / (4 * (CG + 1)))) hCG
        exact this
      have h3 : CG * (2 * (1 / (4 * (CG + 1)))) ≤ 1 := by
        rw [show CG * (2 * (1 / (4 * (CG + 1)))) = CG / (2 * (CG + 1)) by field_simp; ring]
        rw [div_le_one (by positivity)]; linarith
      linarith)
    aX
    (fun ρ z => by
      simp only [aX]; split_ifs
      · exact hXr ρ z
      · exact G.zero_mem_lie)
    (by
      have hpos : (0 : ℝ) < ((S.L : ℝ) ^ j)⁻¹ := by have := S.Lpos; positivity
      have hb' : b < c * (Lr ^ j)⁻¹ := by
        rw [hLr]; simp only [b]; exact mul_lt_mul_of_pos_right hαc hpos
      refine lt_of_le_of_lt ?_ hb'
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ρ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun z => ?_
      simp only [aX]; split_ifs with hz
      · exact hz
      · rw [norm_zero]; positivity)
  have hXE : aX + E = X := by funext ρ z; simp only [E, Pi.add_apply]; abel
  have hWa : Wfa aX = fun l => MultiscaleAverages.Mpow h S.mT S.k (fun _ => True)
      (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) l := by
    funext l
    simp only [Wfa, hXE]
    congr 1
    funext ρ z; simp [cfgX, AverageHolo.moveC, RelativeAverage.oneC]
  set V : ∀ l, Config N (MultiscaleAverages.nn h S.mT S.k l) := fun l =>
    MultiscaleAverages.Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) l
  have hreal : ∀ l, l ≤ j → ∀ ρ x', Lat (Lz h) l x' → RelativeAverage.Rg h j 0 l x' →
      RelativeAverage.Rg h j 0 l (x' + Lz h ^ l • Pi.single ρ 1) → V l ρ (img h (base l) l x') ∈ G.carrier := by
    intro l hl ρ x' a1 a2 a3
    have := hW l hl ρ x' a1 a2 a3
    rw [hWa] at this
    exact this
  -- the levels are `e^{iA'}` on the region
  set t' : ℝ := α₁ * S.L
  have ht0 : 0 ≤ t' := by positivity
  have hct : t' ≤ c := hαc.le
  have ht1 : t' ≤ c1 := hct.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htT : t' ≤ cT / (8 * (Ko + 1)) :=
    hct.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htK : t' ≤ 1 / (Ko + 1) := hct.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hKt1 : Ko * t' ≤ 1 := by
    calc Ko * t' ≤ (Ko + 1) * (1 / (Ko + 1)) := mul_le_mul (by linarith) htK ht0 (by positivity)
      _ = 1 := by field_simp
  have hKtT : 8 * (Ko * t') ≤ cT := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (Ko + 1))).1 htT
    nlinarith
  have hcfg : cfgX X = AverageHolo.moveC RelativeAverage.oneC X := by
    funext ρ z; simp [cfgX, AverageHolo.moveC, RelativeAverage.oneC]
  have hXb : ∀ ρ x, Lat (Lz h) 0 x → RelativeAverage.Rg h j 0 0 x →
      RelativeAverage.Rg h j 0 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
      ‖X ρ (img h (base 0) 0 x)‖ ≤ t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ j)⁻¹ := by
    intro ρ x _ h1 h2
    rw [show base 0 = y from baseOf_zero S hlat, img_zero, show (((2 * h + 1 : ℕ)) : ℝ) = S.L from Lr_hS S]
    have := detB_region_field S hRM hy hX hα0 ρ x h1 h2
    simpa [t', mul_assoc] using this
  have hlev' := hlev S.mT S.k j 0 hjk hn (c0Of S hlat) X t' hXb ht0 ht1
  have hexp : ∀ l, l ≤ j → ∀ ν x', Lat (Lz h) l x' → RelativeAverage.Rg h j 0 l x' →
      RelativeAverage.Rg h j 0 l (x' + Lz h ^ l • Pi.single ν 1) →
      hs (((V l ν (img h (base l) l x') : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤
        Real.exp (Ko * t') - 1 := by
    intro l hl ν x' a1 a2 a3
    obtain ⟨A, hA, hAn⟩ := hlev' l hl ν x' a1 a2 a3
    have hV : V l ν (img h (base l) l x') = expU (Complex.I • A) := by simp only [V, hcfg]; exact hA
    rw [hV, expU_val]
    have hq : ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by push_cast; linarith))
    have hA1 : ‖A‖ ≤ Ko * t' := hAn.trans (mul_le_of_le_one_right (by positivity) hq)
    have hNpos : 0 < N := by omega
    refine (hs_le_opNorm hNpos _).trans ((BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans ?_)
    gcongr
    rw [norm_smul, Complex.norm_I, one_mul]; exact hA1
  -- the hypotheses of `block_transports_mem_G_region`
  set a0 : ℕ → ℝ := fun _ => 4 * (Real.exp (Ko * t') - 1)
  have hdat : ∀ l, l < j → ∀ x, Lat (Lz h) (l + 1) x → RelativeAverage.Rg h j 0 (l + 1) x →
      RelativeAverage.Rg h j 0 (l + 1) (x + Lz h ^ (l + 1) • Pi.single 0 1) →
      ∃ U' : Config N (MultiscaleAverages.nn h S.mT S.k l), IsGField G U' ∧
        (∀ ν z, RelativeAverage.BoxBond (img h (base l) l x) h 0 ν z → U' ν z = V l ν z) ∧
        ∀ μ' ν' z, PlaqIn (boxR (img h (base l) l x) (loD h) (hiD h 0 0)) μ' ν' z →
          hs ((((plaq U' μ' ν' z) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1) ≤ a0 l := by
    intro l hl x hx h0 h1
    set U' : Config N (MultiscaleAverages.nn h S.mT S.k l) := fun ν z =>
      if RelativeAverage.BoxBond (img h (base l) l x) h 0 ν z then V l ν z else 1
    have hU'G : IsGField G U' := fun ν z => by
      simp only [U']
      split_ifs with hb
      · obtain ⟨x'', hx'', s0, s1, rfl⟩ := RelativeAverage.box_site (hn l) (base l) hx h0 h1 hb
        exact hreal l hl.le ν x'' hx'' s0 s1
      · exact one_mem _
    have hbond : ∀ ν z, hs (((U' ν z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) -
        ((RelativeAverage.oneC ν z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) ≤
          Real.exp (Ko * t') - 1 := fun ν z => by
      simp only [U', RelativeAverage.oneC, Units.val_one]
      split_ifs with hb
      · obtain ⟨x'', hx'', s0, s1, rfl⟩ := RelativeAverage.box_site (hn l) (base l) hx h0 h1 hb
        exact hexp l hl.le ν x'' hx'' s0 s1
      · simp only [Units.val_one, sub_self]
        rw [RegularAverages.hs_zero']
        have := Real.add_one_le_exp (Ko * t')
        have : 0 ≤ Ko * t' := by positivity
        linarith
    refine ⟨U', hU'G, fun ν z hb => if_pos hb, fun μ' ν' z _ => ?_⟩
    have hun : ∀ W ∈ [U' μ' z, U' ν' (z + unit _ μ'), U' μ' (z + unit _ ν'), U' ν' z],
        ((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ := by
      intro W hW
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
      rcases hW with rfl | rfl | rfl | rfl <;> exact G.unitary _ (hU'G _ _)
    have hon : ∀ W ∈ [RelativeAverage.oneC (N := N) μ' z, RelativeAverage.oneC ν' (z + unit _ μ'),
        RelativeAverage.oneC μ' (z + unit _ ν'), RelativeAverage.oneC ν' z],
        ((W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ := by
      intro W hW
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
      rcases hW with rfl | rfl | rfl | rfl <;> simp [RelativeAverage.oneC, Submonoid.one_mem]
    have hp := SupportCont.hs_plaq_sub_le U' RelativeAverage.oneC μ' ν' z hun hon
    rw [LevelsBridge.plaq_oneC, Units.val_one] at hp
    have b1 := hbond μ' z
    have b2 := hbond ν' (z + unit _ μ')
    have b3 := hbond μ' (z + unit _ ν')
    have b4 := hbond ν' z
    simp only [a0]
    linarith
  have ha : ∀ l, l < j → 0 ≤ a0 l ∧ a0 l ≤ cT := fun l _ => by
    have hx0 : 0 ≤ Ko * t' := by positivity
    have he1 : Real.exp (Ko * t') - 1 ≤ 2 * (Ko * t') := by
      have := Real.abs_exp_sub_one_le (x := Ko * t') (by rw [abs_of_nonneg hx0]; exact hKt1)
      rw [abs_of_nonneg hx0] at this
      linarith [(abs_le.1 this).2]
    have he0 : 0 ≤ Real.exp (Ko * t') - 1 := by have := Real.add_one_le_exp (Ko * t'); linarith
    simp only [a0]
    constructor <;> linarith
  have hfin := hT j (MultiscaleAverages.nn h S.mT S.k) hn base V a0 hdat ha j le_rfl 0 (fun σ => dvd_zero _)
    (RB_top S j 0).2.1
    ((RelativeAverage.ptEquiv h j).symm
      (fun σ => ⟨SmallFieldBlocks.psi S.toDomSeq j y x σ % (2 * h + 1) ^ j, Nat.mod_lt _ (by positivity)⟩))
  unfold Wf
  rw [dif_pos hlat]
  exact hfin


/-- **The transports are unitary everywhere** for a real small field: `W_𝐔(y, x) ∈ G` at the points of `𝐁` and
`W_𝐔(y, x) = 1` elsewhere. -/
theorem Wf_unitary (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁)
      (hXr : ∀ μ x, X μ x ∈ G.lie) (hαc : α₁ * S.L < c),
      ∀ y x, ((Wf S (cfgX X) y x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈
        unitaryGroup (Fin N) ℂ := by
  obtain ⟨c, hc, hW⟩ := Wf_mem_G h₀ hh₀ G hGc hN
  refine ⟨c, hc, fun S hSL hRM hn X α₁ hX hα0 hXr hαc y x => ?_⟩
  subst hSL
  by_cases hlat : InLat S.L (jj y) y
  · exact G.unitary _ (hW S rfl hRM hn hX hα0 hXr hαc y ((mem_detB_iff_inLat S y).2 hlat) x)
  · unfold Wf
    rw [dif_neg hlat]
    simp

lemma pairForm0_eq_P0 (f g : Site NF → Matrix (Fin N) (Fin N) ℂ) :
    SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ)) f g =
      (((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 4 * P0 f g := by
  simp [SequenceOperators.pairForm0, P0, wpair_apply, Finset.mul_sum, a1]

lemma P0_smul_left (c : ℂ) (f g : Site NF → Matrix (Fin N) (Fin N) ℂ) : P0 (c • f) g = c * P0 f g := by
  rw [P0_apply', P0_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Pi.smul_apply, Matrix.smul_mul, ntr]
  rw [Matrix.trace_smul, smul_eq_mul]
  ring

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(i), `Δ'_𝖺` is symmetric and positive definite for a gauge field, on the torus**: for a real
regular field `X` with `α₁L` small and the hypotheses `ScalarHyp` of the fine model, `⟨Δ'_𝖺λ, λ⟩` is real and positive
for every nonzero `0`-form `λ` with values in `𝔤`. -/
theorem DeltaP_pos_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ} (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hXr : ∀ μ x, X μ x ∈ G.lie) (hαc : α₁ * S.L < c)
      (lam : Site NF → Matrix (Fin N) (Fin N) ℂ), (∀ x, lam x ∈ G.lie) → lam ≠ 0 →
      (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ))
          (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 lam)
          lam).im = 0 ∧
      0 < (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ))
          (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 lam)
          lam).re := by
  obtain ⟨c, hc, hWu⟩ := Wf_unitary h₀ hh₀ G hGc hN
  refine ⟨c, hc, fun S hSL hRM hn X α₁ η δ H hXr hαc lam hl hl0 => ?_⟩
  subst hSL
  have hWU := hWu S rfl hRM hn H.hX H.hα0 hXr hαc
  have hU : ∀ μ x, ((cfgX X μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun μ x => G.unitary _ (RelativeAverage.exp_mem_of_lie G (hXr μ x))
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hα32 : α₁ ≤ 1 / 32 := by nlinarith [H.hα, H.hα0]
  have hE : ∀ x μ, ∀ Z : Matrix (Fin N) (Fin N) ℂ, hs (Ad (cfgX X μ x) Z - Z) ≤
      (6 * α₁) * (S.toDomSeq).L * (((S.toDomSeq).L : ℝ) ^ (S.toDomSeq).sc (x + unit _ μ))⁻¹ * hs Z :=
    fun x μ Z => hE_of_reg S H.hX H.hα0 hα32 x μ Z
  have hsm : (4 * (6 * α₁) + (6 * α₁) ^ 2) * (6 * ((S.toDomSeq).L : ℝ) ^ 2) + 6 * Real.sqrt N * η ≤ 1 / 8 := by
    simpa only [toDomSeq_L] using H.hsmall
  have hcs : cstar lam = lam := by funext x; exact (hl x).1
  obtain ⟨him, hre⟩ := DeltaS_pos S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ (6 * α₁) η (by linarith [H.hα0]) H.hη hE
    H.hW1 (fun y hy x hx Z => (H.hW y hy x hx Z).1) hsm hU hWU lam hcs hl0
  rw [pairForm0_eq_P0, DeltaP_eq, LinearMap.smul_apply, P0_smul_left]
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set z := P0 (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)) lam) lam
  have ha0 := SequenceAverages.a0_pos S
  have e : a ^ 4 * ((a ^ 2)⁻¹ * z) = ((SequenceAverages.a0 S ^ 2 : ℝ) : ℂ) * z := by
    have ha : a ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
    simp only [a]; push_cast; field_simp
  rw [e, Complex.re_ofReal_mul, Complex.im_ofReal_mul, him, mul_zero]
  exact ⟨rfl, mul_pos (by positivity) hre⟩


set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(i), `G'` is symmetric and positive definite for a gauge field, on the torus**: for a real
regular field `X` with `α₁L` small and the hypotheses of the operator bridge, `⟨G'λ, λ⟩` is real and positive for
every nonzero `0`-form `λ` with values in `𝔤`. -/
theorem Gp_pos_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
      (hGG : G.carrier ≤ G.complexified)
      {X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ} {α₁ η δ : ℝ} (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η Set.univ δ)
      (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ) ≤ RMS)
      (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ) ≤ RMS)
      (hsmallT : CTd S N δ α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
      (hXr : ∀ μ x, X μ x ∈ G.lie) (hαc : α₁ * S.L < c)
      (lam : Site NF → Matrix (Fin N) (Fin N) ℂ), (∀ x, lam x ∈ G.lie) → lam ≠ 0 →
      (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ))
          (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
            Set.univ lam) lam).im = 0 ∧
      0 < (SequenceOperators.pairForm0 (((SequenceAverages.a0 S : ℝ) : ℂ))
          (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
            Set.univ lam) lam).re := by
  obtain ⟨c, hc, hWu⟩ := Wf_unitary h₀ hh₀ G hGc hN
  obtain ⟨c', hc', hB⟩ := ops_bridge_torus h₀ hh₀ G hGc hG
  refine ⟨min c c', lt_min hc hc', fun S hSL hRM hn hGG X α₁ η δ H hRMb hRMs4 hsmallT hXr hαc lam hl hl0 => ?_⟩
  subst hSL
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  have hXc : ∀ μ x, X μ x ∈ G.lieC := fun μ x => AverageHolo.lie_subset_lieC' (hXr μ x)
  obtain ⟨hGp, -, -⟩ := hB S rfl hRM hn hGG H hRMb hRMs4 hsmallT hXc (lt_of_lt_of_le hαc (min_le_right _ _)) ha
  have hWU := hWu S rfl hRM hn H.hX H.hα0 hXr (lt_of_lt_of_le hαc (min_le_left _ _))
  have hU : ∀ μ x, ((cfgX X μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) ∈ unitaryGroup (Fin N) ℂ :=
    fun μ x => G.unitary _ (RelativeAverage.exp_mem_of_lie G (hXr μ x))
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hα32 : α₁ ≤ 1 / 32 := by nlinarith [H.hα, H.hα0]
  have hE : ∀ x μ, ∀ Z : Matrix (Fin N) (Fin N) ℂ, hs (Ad (cfgX X μ x) Z - Z) ≤
      (6 * α₁) * (S.toDomSeq).L * (((S.toDomSeq).L : ℝ) ^ (S.toDomSeq).sc (x + unit _ μ))⁻¹ * hs Z :=
    fun x μ Z => hE_of_reg S H.hX H.hα0 hα32 x μ Z
  have hsm : (4 * (6 * α₁) + (6 * α₁) ^ 2) * (6 * ((S.toDomSeq).L : ℝ) ^ 2) + 6 * Real.sqrt N * η ≤ 1 / 8 := by
    simpa only [toDomSeq_L] using H.hsmall
  have hcs : cstar lam = lam := by funext x; exact (hl x).1
  have hP : piD Set.univ lam = lam := by funext x; simp [piD_apply]
  obtain ⟨him, hre⟩ := Gp'_pos S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ (6 * α₁) η (by linarith [H.hα0]) H.hη hE
    H.hW1 (fun y hy x hx Z => (H.hW y hy x hx Z).1) hsm hU hWU lam hcs hP hl0
  -- `⟨πv, λ⟩ = ⟨v, λ⟩` for `λ` with values in `𝔤^c`
  have hpi : ∀ v : Site NF → Matrix (Fin N) (Fin N) ℂ, P0 (SequenceOperators.piF0 hG Set.univ v) lam = P0 v lam :=
    fun v => by
      rw [P0_apply', P0_apply']
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : SequenceOperators.piF0 hG Set.univ v x = piProj hG (v x) := by simp [SequenceOperators.piF0]
      rw [hx, ntr_proj_symm hG, RelativeAverage.piProj_self hG (AverageHolo.lie_subset_lieC' (hl x))]
  rw [pairForm0_eq_P0, hGp, LinearMap.smul_apply, P0_smul_left, Module.End.mul_apply, hpi]
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set z := P0 (Gp' S.toDomSeq (cfgX X) (Wf S (cfgX X)) Set.univ lam) lam
  have ha0 := SequenceAverages.a0_pos S
  have e : a ^ 4 * (a ^ 2 * z) = ((SequenceAverages.a0 S ^ 6 : ℝ) : ℂ) * z := by
    simp only [a]; push_cast; ring
  rw [e, Complex.re_ofReal_mul, Complex.im_ofReal_mul, him, mul_zero]
  exact ⟨rfl, mul_pos (by positivity) hre⟩

end SFBounds
end CoreLean

end
