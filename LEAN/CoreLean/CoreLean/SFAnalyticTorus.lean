/-
`thm:small-field`(ii) on the torus, the averages of `1`-forms: for a regular field `X₀` with `α₁L` small, the map
`X ↦ (Q(e^{iX})J)(c)` is analytic at `X₀` for every `1`-form `J` and every bond `c` of the layers
(`QGood1_torus`, `SFAnalytic.Qcomp_analyticAt`).
-/
module

public import CoreLean.SFAnalytic

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal
  MultiscaleAverages AverageHolo RelativeAverage LatticePaths RegularAverages BlockPaths AxialStraightLattice
  AxialReference BoxGeometry

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

lemma cfgX_analyticAt {n : ℕ} [NeZero n] (X₀ : Fin 4 → Site n → Mat) (μ : Fin 4) (z : Site n) :
    AnalyticAt ℂ (fun X : Fin 4 → Site n → Mat => ((cfgX X μ z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) X₀ := by
  have h1 : AnalyticAt ℂ (fun X : Fin 4 → Site n → Mat => X μ z) X₀ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => Mat) z).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → Mat) μ)).analyticAt X₀
  simp only [cfgX, expU_val]
  exact (NormedSpace.exp_analytic _).comp_of_eq (h1.fun_const_smul (c := Complex.I)) rfl

/-- **`thm:small-field`(ii) for the averages of `1`-forms, on the torus**: `X ↦ (Q(e^{iX})J)(c)` is analytic at every
regular `X₀` with `α₁L` small. -/
theorem Qseq_analyticAt_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      {X₀ : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X₀ α₁) (hα0 : 0 ≤ α₁) (hαc : α₁ * S.L ≤ c)
      (J : Fin 4 → Site NF → Mat) (cb : SequenceIndex.LBond S),
      AnalyticAt ℂ (fun X => SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) J cb) X₀ := by
  obtain ⟨c, hc, hgood⟩ := QGood1_torus h₀ hh₀ G hGc hN
  refine ⟨c, hc, fun S hSL hRM hn X₀ α₁ hX hα0 hαc J cb => ?_⟩
  subst hSL
  simp only [SequenceAverages.Qseq_apply]
  exact SFAnalytic.Qcomp_analyticAt (fun X => cfgX X) (cfgX_analyticAt X₀) hn J cb.1.1 cb.2.1 _ _
    (hgood S rfl hRM hn hX hα0 hαc cb)


open Classical in
/-- The configuration `V` on the bonds of the block of `y` and `id` elsewhere. -/
def blockCfg {n : ℕ} [NeZero n] (h : ℕ) (V : Config N n) (y : Site n) : Config N n :=
  fun ν z => if Bm y h z ∧ Bm y h (z + unit n ν) then V ν z else 1
/-- **`thm:small-field`(ii) for the transports, on the torus**: `X ↦ W_{e^{iX}}(y, x)` is analytic at every regular
`X₀` with `α₁L` small (the cone condition `QGood1` on the region of `y` and `GoodAt` at its points, as in
`QGood1_torus`; `SFAnalytic.Mpow_analyticAt`, `trans_analyticAt`, `trans_local` along the recursion of `WB`). -/
theorem Wf_analyticAt_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁) (hαc : α₁ * S.L ≤ c),
      ∀ y ∈ detB S.toDomSeq, ∀ x,
        AnalyticAt ℂ (fun X' => ((Wf S (cfgX X') y x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) X := by
  classical
  obtain ⟨c1, Ko, hc1, hKo, hlev⟩ := LevelsBridge.levels_expX h₀ G hGc hN hh₀
  have hcg : ∀ μ : Fin 4, ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), U.IsGaugeField → 4 * h₀ + 4 ≤ n → ∀ (y : Site n) (α₀ α₁ : ℝ),
        0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h₀) (hiD h₀ μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h₀ μ ρ z → ‖A' ρ z‖ ≤ α₁) →
          GoodAt (moveC U A') y h₀ ∧ GoodAt (moveC U A') (cPlus y μ h₀) h₀ ∧ LoopsGood (moveC U A') y μ h₀ ∧
          ∀ B : Fin 4 → Site n → Mat, (∀ ρ z, BoxBond y h₀ μ ρ z → B ρ z = 0) →
            Qlin (moveC U A') y μ h₀ B = 0 := fun μ => core_good (N := N) h₀ μ
  choose c2f hc2f hcgf using hcg
  set c2 := min (min (c2f 0) (c2f 1)) (min (c2f 2) (c2f 3))
  have hc2 : 0 < c2 := lt_min (lt_min (hc2f 0) (hc2f 1)) (lt_min (hc2f 2) (hc2f 3))
  have hc2le : ∀ μ, c2 ≤ c2f μ := fun μ => by
    fin_cases μ
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  set c := min c1 (c2 / (Ko + 1)) with hc_def
  have hc0 : 0 < c := lt_min hc1 (by positivity)
  refine ⟨c, hc0, ?_⟩
  intro S hSL
  subst hSL
  set h := SequenceAverages.hS S with hhd
  have hh : 1 ≤ h := hh₀
  intro hRM hn X α₁ hX hα0 hαc y hy x
  obtain ⟨hlat, hjk, -⟩ := detB_facts S hy
  set j := jj y
  set c0 := c0Of S hlat
  set base : ∀ l, Site (nn h S.mT S.k l) := LevelsBridge.baseOf h S.mT S.k c0 j
  set t' : ℝ := α₁ * S.L
  have ht0 : 0 ≤ t' := by positivity
  have ht1 : t' ≤ c1 := hαc.trans (min_le_left _ _)
  have hKt : Ko * t' ≤ c2 := by
    have h2 : t' ≤ c2 / (Ko + 1) := hαc.trans (min_le_right _ _)
    calc Ko * t' ≤ Ko * (c2 / (Ko + 1)) := mul_le_mul_of_nonneg_left h2 hKo
      _ ≤ (Ko + 1) * (c2 / (Ko + 1)) := by gcongr; linarith
      _ = c2 := by field_simp
  have hLr : (((2 * h + 1 : ℕ)) : ℝ) = S.L := Lr_hS S
  have hcfg : cfgX X = moveC oneC X := by
    funext ρ z; simp [cfgX, AverageHolo.moveC, RelativeAverage.oneC]
  have hXb : ∀ ρ x, BoxGeometry.Lat (Lz h) 0 x → Rg h j (0 : Fin 4) 0 x → Rg h j (0 : Fin 4) 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
      ‖X ρ (img h (base 0) 0 x)‖ ≤ t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ j)⁻¹ := by
    intro ρ x _ h1 h2
    rw [show base 0 = y from baseOf_zero S hlat, img_zero, hLr]
    have := detB_region_field S hRM hy hX hα0 ρ x h1 h2
    simpa [t', mul_assoc] using this
  have hlev' := hlev S.mT S.k j (0 : Fin 4) hjk hn c0 X t' hXb ht0 ht1
  -- the field `A'` of the level `l` and the agreement on the region
  have hlevel : ∀ l, l < j → ∃ A' : Fin 4 → Site (nn h S.mT S.k l) → Mat,
      (∀ ν z, ‖A' ν z‖ ≤ Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹) ∧
      ∀ ν x, BoxGeometry.Lat (Lz h) l x → Rg h j (0 : Fin 4) l x → Rg h j (0 : Fin 4) l (x + Lz h ^ l • Pi.single ν 1) →
        Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) l ν (img h (base l) l x) =
          moveC oneC A' ν (img h (base l) l x) := by
    intro l hl
    set P : Fin 4 → Site (nn h S.mT S.k l) → Prop := fun ν z => ∃ x, BoxGeometry.Lat (Lz h) l x ∧
      Rg h j (0 : Fin 4) l x ∧ Rg h j (0 : Fin 4) l (x + Lz h ^ l • Pi.single ν 1) ∧ z = img h (base l) l x
    have hex : ∀ ν z, P ν z → ∃ A : Mat,
        Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) l ν z = expU (Complex.I • A) ∧
          ‖A‖ ≤ Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ := by
      rintro ν z ⟨x, hx, h1, h2, rfl⟩
      obtain ⟨A, hA, hAn⟩ := hlev' l hl.le ν x hx h1 h2
      exact ⟨A, by rw [hcfg]; exact hA, hAn⟩
    refine ⟨fun ν z => if hz : P ν z then (hex ν z hz).choose else 0, fun ν z => ?_, fun ν x hx h1 h2 => ?_⟩
    · simp only
      split_ifs with hz
      · exact (hex ν z hz).choose_spec.2
      · simp only [norm_zero]; positivity
    · have hz : P ν (img h (base l) l x) := ⟨x, hx, h1, h2, rfl⟩
      have hc := (hex ν _ hz).choose_spec.1
      simp only [moveC, dif_pos hz, RelativeAverage.oneC, mul_one]
      exact hc
  have hα'c : ∀ l μ, Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ c2f μ := fun l μ => by
    have hq' : ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (one_le_pow₀ (by push_cast; linarith))
    have : Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ Ko * t' :=
      mul_le_of_le_one_right (by positivity) hq'
    linarith [hc2le μ]
  -- the sites of a box as images of the region
  have himg : ∀ l x' (w : Site (nn h S.mT S.k l)), BoxGeometry.Lat (Lz h) l x' →
      w = img h (base l) l (x' + Lz h ^ l • rep (img h (base l) l x') h w) := fun l x' w hx' => by
    rw [← img_add (base l) hx', StraightExtension.ofs_rep]
  have hlatv : ∀ l x' (v : Fin 4 → ℤ), BoxGeometry.Lat (Lz h) l x' → BoxGeometry.Lat (Lz h) l (x' + Lz h ^ l • v) :=
    fun l x' v hx' σ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (hx' σ).add (dvd_mul_right _ _)
  have hsucc : ∀ l x' (w : Site (nn h S.mT S.k l)) (κ ν : Fin 4),
      (Bm (img h (base l) l x') h w ∨ Bp (img h (base l) l x') h κ w) →
      x' + Lz h ^ l • rep (img h (base l) l x') h w + Lz h ^ l • Pi.single ν 1 =
        x' + Lz h ^ l • rep (img h (base l) l x') h (w + unit _ ν) := fun l x' w κ ν hw => by
    rw [StraightExtension.rep_succ (hn l) hw ν, smul_add, add_assoc]
  -- `GoodAt` at a point of the region of the level `l + 1`
  have hgoodpt : ∀ l, l < j → ∀ x'', BoxGeometry.Lat (Lz h) (l + 1) x'' → Rg h j (0 : Fin 4) (l + 1) x'' →
      GoodAt (Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) l) (img h (base l) l x'') h := by
    intro l hl x'' hx'' hr''
    obtain ⟨A', hA'b, hA'eq⟩ := hlevel l hl
    have hx''l : BoxGeometry.Lat (Lz h) l x'' := fun σ => (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hx'' σ)
    have hg := (hcgf (0 : Fin 4) oneC LevelsBridge.oneC_gauge (hn l) (img h (base l) l x'') 0 _ le_rfl (by positivity)
      (hc2f (0 : Fin 4)).le (hα'c l (0 : Fin 4))
      (fun μ' ν' z _ => by simp [LevelsBridge.plaq_oneC, CoreLean.SupportCont.hs_zero]) A'
      (fun ρ z _ => hA'b ρ z)).1
    have h42 : 4 * h + 2 ≤ nn h S.mT S.k l := le_trans (by omega : 4 * h + 2 ≤ 4 * h + 4) (hn l)
    refine (goodAt_local h42 fun μ z hz hz' => ?_).2 hg
    rw [himg l x'' z hx''l]
    refine hA'eq μ _ (hlatv l x'' _ hx''l) (rg_bm hr'' hz) ?_
    rw [hsucc l x'' z (0 : Fin 4) μ (Or.inl hz)]
    exact rg_bm hr'' hz'
  -- the induction over the levels
  have key : ∀ l, l ≤ j → ∀ κ x', BoxGeometry.Lat (Lz h) l x' → Rg h j (0 : Fin 4) l x' →
      Rg h j (0 : Fin 4) l (x' + Lz h ^ l • Pi.single κ 1) →
      SFCov.QGood1 h S.mT S.k (cfgX X) l κ (img h (base l) l x') := by
    intro l
    induction l with
    | zero => intro _ _ _ _ _ _; trivial
    | succ l ih =>
        intro hl κ x' hx' h1 h2
        have hlk : l < S.k := lt_of_lt_of_le (by omega) hjk
        have hup := LevelsBridge.up_img h S.mT S.k base l hlk
          (LevelsBridge.base_up h S.mT S.k c0 j l (by omega) hlk) x' hx'
        have hx'l : BoxGeometry.Lat (Lz h) l x' := fun σ =>
          (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hx' σ)
        have hcP : cPlus (img h (base l) l x') κ h = img h (base l) l (x' + Lz h ^ (l + 1) • Pi.single κ 1) := by
          unfold cPlus
          rw [img_add (base l) hx'l]
          congr 1
          funext σ
          by_cases hσ : σ = κ
          · subst hσ; simp [Pi.single_apply, pow_succ, Lz]
          · simp [Pi.single_apply, hσ]
        have hlat2 : BoxGeometry.Lat (Lz h) (l + 1) (x' + Lz h ^ (l + 1) • Pi.single κ 1) := hlatv (l + 1) x' _ hx'
        obtain ⟨A', hA'b, hA'eq⟩ := hlevel l (by omega)
        have hcore := hcgf κ oneC LevelsBridge.oneC_gauge (hn l) (img h (base l) l x') 0 _ le_rfl (by positivity)
          (hc2f κ).le (hα'c l κ)
          (fun μ' ν' z _ => by simp [LevelsBridge.plaq_oneC, CoreLean.SupportCont.hs_zero]) A'
          (fun ρ z _ => hA'b ρ z)
        have h42 : 4 * h + 2 ≤ nn h S.mT S.k l := le_trans (by omega : 4 * h + 2 ≤ 4 * h + 4) (hn l)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hup]; exact hgoodpt l (by omega) x' hx' h1
        · rw [hup, hcP]; exact hgoodpt l (by omega) _ hlat2 h2
        · rw [hup]
          refine (loopsGood_local h42 fun ν z hz hz' => ?_).2 hcore.2.2.1
          rw [himg l x' z hx'l]
          refine hA'eq ν _ (hlatv l x' _ hx'l) (rg_box h1 h2 hz) ?_
          rw [hsucc l x' z κ ν hz]
          exact rg_box h1 h2 hz'
        · intro ρ z hb
          rw [hup] at hb
          rw [himg l x' z hx'l]
          refine ih (by omega) ρ _ (hlatv l x' _ hx'l) (rg_box h1 h2 hb.1) ?_
          rw [hsucc l x' z κ ρ hb.1]
          exact rg_box h1 h2 hb.2
  -- the recursion of `WB`
  have hWB : ∀ l, l ≤ j → ∀ y' : Fin 4 → ℤ, BoxGeometry.Lat (Lz h) l y' → Rg h j (0 : Fin 4) l y' →
      ∀ p : Fin l → Pts h, AnalyticAt ℂ (fun X' => ((WB h (nn h S.mT S.k) base
        (fun l => Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') l) l y' p : GLN) : Mat)) X := by
    intro l
    induction l with
    | zero => intro _ _ _ _ _; simp only [WB, Units.val_one]; exact analyticAt_const
    | succ l ih =>
        intro hl y' hy' hr p
        have hlk : l < S.k := lt_of_lt_of_le (by omega) hjk
        have h42 : 4 * h + 2 ≤ nn h S.mT S.k l := le_trans (by omega : 4 * h + 2 ≤ 4 * h + 4) (hn l)
        have hy'l : BoxGeometry.Lat (Lz h) l y' := fun σ => (pow_dvd_pow (Lz h) (Nat.le_succ l)).trans (hy' σ)
        have hrec := ih (by omega) (y' + Lz h ^ l • offP h (p 0)) (hlatv l y' _ hy'l) (rg_site hr (p 0)) (Fin.tail p)
        set V : (Fin 4 → Site NF → Mat) → Config N (nn h S.mT S.k l) := fun X' =>
          Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X') l
        set z0 := img h (base l) l y'
        have hloc : ∀ X', trans (V X') z0 h (p 0) = trans (blockCfg h (V X') z0) z0 h (p 0) := fun X' =>
          trans_local h42 (fun ν z hz hz' => by simp only [blockCfg]; rw [if_pos ⟨hz, hz'⟩]) (p 0)
        have hVb : ∀ ν z, AnalyticAt ℂ (fun X' => ((blockCfg h (V X') z0 ν z : GLN) : Mat)) X := fun ν z => by
          simp only [blockCfg]
          split_ifs with hb
          · rw [himg l y' z hy'l]
            refine SFAnalytic.Mpow_analyticAt (fun X' => cfgX X') (cfgX_analyticAt X) hn l hlk.le ν _ ?_
            refine key l (by omega) ν _ (hlatv l y' _ hy'l) (rg_bm hr hb.1) ?_
            rw [hsucc l y' z (0 : Fin 4) ν (Or.inl hb.1)]
            exact rg_bm hr hb.2
          · exact analyticAt_const
        have hg := hgoodpt l (by omega) y' hy' hr
        have hgb : GoodAt (blockCfg h (V X) z0) z0 h :=
          (goodAt_local h42 fun ν z hz hz' => by simp only [blockCfg]; rw [if_pos ⟨hz, hz'⟩]).1 hg
        have htr := trans_analyticAt (fun X' => blockCfg h (V X') z0) hVb z0 h (p 0) (hgb.1 (p 0))
          ((hgb.2 (p 0)).trans (by norm_num))
        simp only [WB, Units.val_mul]
        exact (htr.congr (Filter.Eventually.of_forall fun X' => by
          simp only [V, z0]; rw [hloc X'])).fun_mul hrec
  have e : ∀ X' : Fin 4 → Site NF → Mat, Wf S (cfgX X') y x = Wlev S (cfgX X') j y hlat x := fun X' => by
    unfold Wf; rw [dif_pos hlat]
  simp only [e]
  exact hWB j le_rfl 0 (fun σ => dvd_zero _) (RB_top S j 0).2.1 _

end SFBounds
end CoreLean

end
