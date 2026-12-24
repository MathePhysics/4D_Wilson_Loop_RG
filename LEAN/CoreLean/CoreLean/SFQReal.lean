/-
`thm:small-field`(i), the reality of the averages of `1`-forms at a real small field on the torus: for a regular field
`X` with values in `𝔤` and `α₁L` small, the cone condition `QGoodLie` holds at every bond of the layers for `𝐔 = e^{iX}`,
so that `Q_j(e^{iX})` maps the forms with values in `𝔤` to values in `𝔤` there (`Qseq_mem_lie_torus`).

On the region of a bond (`levels_expX`) the levels are `M^l(e^{iX}) = e^{iA'_l}` with `‖A'_l‖ ≤ K_oα₁L·L^{-(j-l)}`;
they lie in `G` there (`levels_real_G`, as in `Wf_mem_G`), so that `A'_l ∈ 𝔤` (`log_mem_lie`, `LogM_exp`), and
`rayLie_of_regular` gives `RayLie` at the boxes of the cone.
-/
module

public import CoreLean.QLie
public import CoreLean.SFPosBlock

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity SFLocal
  MultiscaleAverages AverageHolo RelativeAverage LatticePaths
  RegularAverages BlockPaths AxialStraightLattice AxialReference BoxGeometry MeanTransports LatticeKappa

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc

/-- An exponent of an element of `G` near `id` lies in `𝔤`. -/
lemma exp_lie_of_mem (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ A : Mat, ‖A‖ ≤ r → expU (Complex.I • A) ∈ G.carrier → A ∈ G.lie := by
  obtain ⟨rl, hrl, hrl4, hlog⟩ := log_mem_lie G hGc
  refine ⟨rl / 2, by positivity, fun A hA hG => ?_⟩
  have hl2 := Real.log_two_gt_d9
  have hA1 : ‖A‖ ≤ 1 / 8 := hA.trans (by linarith)
  have hIA : ‖Complex.I • A‖ = ‖A‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have hW : ‖((expU (Complex.I • A) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ 2 * ‖A‖ := by
    rw [expU_val]
    refine (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans ?_
    rw [hIA]
    have h0 : 0 ≤ ‖A‖ := norm_nonneg _
    have := Real.abs_exp_sub_one_le (x := ‖A‖) (by rw [abs_of_nonneg h0]; linarith)
    rw [abs_of_nonneg h0] at this
    linarith [(abs_le.1 this).2]
  obtain ⟨hm, -, -⟩ := hlog _ hG (2 * ‖A‖) hW (by linarith)
  rwa [expU_val, LogM_exp (by rw [hIA]; linarith), smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero,
    one_smul] at hm
-- The proof propagates real Lie algebra membership through the dependent levels.
/-- The reality condition for one averaging cone follows from small real
logarithms on its fine region. -/
theorem QGoodLie_of_region_active (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      ∀ (hn : ∀ l, l < S.k → 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
        {j : ℕ} {y : Site NF} {κ : Fin 4}, (j, y, κ) ∈ QB S →
        ∀ {X : Form1 N NF} {t : ℝ}, 0 ≤ t → t < c → (∀ μ x, X μ x ∈ G.lie) →
        (∀ ρ (x : Fin 4 → ℤ), Rg (SequenceAverages.hS S) j κ 0 x →
          Rg (SequenceAverages.hS S) j κ 0 (x + Lz (SequenceAverages.hS S) ^ 0 • Pi.single ρ 1) →
            ‖X ρ (y + fun σ => (x σ : ZMod NF))‖ ≤ t * ((S.L : ℝ) ^ j)⁻¹) →
        QLie.QGoodLie G (SequenceAverages.hS S) S.mT S.k (cfgX X) j κ
          (SequenceAverages.crd S j (S.ef y)) := by
  classical
  obtain ⟨c1, Ko, hc1, hKo, hlev⟩ := LevelsBridge.levels_expX_active h₀ G hGc hN hh₀
  have hcg : ∀ μ : Fin 4, ∃ c : ℝ, 0 < c ∧
      ∀ {n : ℕ} [NeZero n] (U : Config N n), IsGField G U → 4 * h₀ + 4 ≤ n → ∀ (y : Site n) (α₀ α₁ : ℝ),
        0 ≤ α₀ → 0 ≤ α₁ → α₀ ≤ c → α₁ ≤ c →
        (∀ μ' ν' z, PlaqIn (boxR y (loD h₀) (hiD h₀ μ μ)) μ' ν' z →
          hs (((plaq U μ' ν' z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1) ≤ α₀) →
        ∀ A' : Fin 4 → Site n → Mat, (∀ ρ z, A' ρ z ∈ G.lie) → (∀ ρ z, BoxBond y h₀ μ ρ z → ‖A' ρ z‖ ≤ α₁) →
        ∀ V : Config N n, (∀ ν z, InBoxB y h₀ μ z → InBoxB y h₀ μ (z + unit n ν) → V ν z = moveC U A' ν z) →
          QLie.RayLie G V y μ h₀ := fun μ => QLie.rayLie_of_regular (N := N) G hGc h₀ μ
  choose c2f hc2f hcgf using hcg
  set c2 := min (min (c2f 0) (c2f 1)) (min (c2f 2) (c2f 3))
  have hc2 : 0 < c2 := lt_min (lt_min (hc2f 0) (hc2f 1)) (lt_min (hc2f 2) (hc2f 3))
  have hc2le : ∀ μ, c2 ≤ c2f μ := fun μ => by
    fin_cases μ
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨cG, CG, hcG, hCG, hmem⟩ := RelativeAverage.levels_real_G_active G hGc h₀ hh₀
  obtain ⟨re, hre, hexl⟩ := exp_lie_of_mem (N := N) G hGc
  set c := min (min c1 (c2 / (Ko + 1))) (min (min cG (1 / (4 * (CG + 1)))) (re / (Ko + 1))) with hc_def
  have hc0 : 0 < c := lt_min (lt_min hc1 (by positivity)) (lt_min (lt_min hcG (by positivity)) (by positivity))
  have hccG : c ≤ cG := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcCG : c ≤ 1 / (4 * (CG + 1)) := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcre : c ≤ re / (Ko + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c, hc0, ?_⟩
  intro S hSL
  subst hSL
  set h := SequenceAverages.hS S with hhd
  have hh : 1 ≤ h := hh₀
  intro hn j yf κ0 hq X t' ht0 htc hXr hX
  have hq' := hq
  simp only [QB, mem_filter, mem_product, mem_range, mem_univ, true_and] at hq'
  obtain ⟨hjk', hlat, -⟩ := hq'
  have hjk : j ≤ S.k := by omega
  show QLie.QGoodLie G h S.mT S.k (cfgX X) j κ0 (SequenceAverages.crd S j (S.ef yf))
  rw [crd_ef S hjk hlat]
  set c0 := c0Of S hlat
  set base : ∀ l, Site (nn h S.mT S.k l) := LevelsBridge.baseOf h S.mT S.k c0 j
  have hct : t' ≤ c := htc.le
  have ht1 : t' ≤ c1 := hct.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKt : Ko * t' ≤ c2 := by
    have h2 : t' ≤ c2 / (Ko + 1) := hct.trans ((min_le_left _ _).trans (min_le_right _ _))
    calc Ko * t' ≤ Ko * (c2 / (Ko + 1)) := mul_le_mul_of_nonneg_left h2 hKo
      _ ≤ (Ko + 1) * (c2 / (Ko + 1)) := by gcongr; linarith
      _ = c2 := by field_simp
  have hKre : Ko * t' ≤ re := by
    have h2 : t' ≤ re / (Ko + 1) := hct.trans hcre
    calc Ko * t' ≤ Ko * (re / (Ko + 1)) := mul_le_mul_of_nonneg_left h2 hKo
      _ ≤ (Ko + 1) * (re / (Ko + 1)) := by gcongr; linarith
      _ = re := by field_simp
  have hLr : (((2 * h + 1 : ℕ)) : ℝ) = S.L := Lr_hS S
  have hcfg : cfgX X = moveC oneC X := by
    funext ρ z; simp [cfgX, AverageHolo.moveC, RelativeAverage.oneC]
  have hXb : ∀ ρ x, BoxGeometry.Lat (Lz h) 0 x → Rg h j κ0 0 x → Rg h j κ0 0 (x + Lz h ^ 0 • Pi.single ρ 1) →
      ‖X ρ (img h (base 0) 0 x)‖ ≤ t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ j)⁻¹ := by
    intro ρ x _ h1 h2
    rw [show base 0 = yf from baseOf_zero S hlat, img_zero, hLr]
    exact hX ρ x h1 h2
  have hlev' := hlev S.mT S.k j κ0 hjk hn c0 X t' hXb ht0 ht1
  -- the levels lie in `G` on the region
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hLr' : Lr = S.L := Lr_hS S
  set b : ℝ := t' * ((S.L : ℝ) ^ j)⁻¹
  set aX : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ := fun ρ z => if ‖X ρ z‖ ≤ b then X ρ z else 0
  set E : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ := fun ρ z => X ρ z - aX ρ z
  set Wfa : (Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ) →
      ∀ l, Config N (MultiscaleAverages.nn h S.mT S.k l) := fun a l =>
    MultiscaleAverages.Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ))
      (AverageHolo.moveC RelativeAverage.oneC (a + E)) l
  have hE0 : ∀ ρ x', Lat (Lz h) 0 x' → Rg h j κ0 0 x' →
      Rg h j κ0 0 (x' + Lz h ^ 0 • Pi.single ρ 1) → E ρ (img h (base 0) 0 x') = 0 := by
    intro ρ x' _ h1 h2
    rw [show base 0 = yf from baseOf_zero S hlat, img_zero]
    have hb : ‖X ρ (yf + fun σ => ((x' σ : ℤ) : ZMod NF))‖ ≤ b := hX ρ x' h1 h2
    simp only [E, aX]
    rw [if_pos hb, sub_self]
  have hlt : ∀ l, l < j → l < S.k := fun l hl => lt_of_lt_of_le hl hjk
  have hup : ∀ l, l < j → ∀ x', Lat (Lz h) (l + 1) x' →
      MultiscaleAverages.up h S.mT S.k l (img h (base (l + 1)) (l + 1) x') = img h (base l) l x' := fun l hl x' hx' =>
    LevelsBridge.up_img h S.mT S.k base l (hlt l hl)
      (LevelsBridge.base_up h S.mT S.k (c0Of S hlat) j l hl (hlt l hl)) x' hx'
  have hW := hmem j κ0 (MultiscaleAverages.nn h S.mT S.k) (fun l hl => hn l (hl.trans_le hjk)) base (fun _ => RelativeAverage.oneC)
    (fun a => LevelsBridge.Bchain h S.mT S.k a) (fun a => LevelsBridge.gchain h S.mT S.k a) Wfa (fun _ => 0) c 0
    (fun _ _ _ => G.carrier.one_mem)
    (fun l hl ρ x' hx' _ _ => ⟨fun μ' ν' z _ => by simp [LevelsBridge.plaq_oneC, CoreLean.SupportCont.hs_zero],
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
        rw [hLr']; simp only [b]; exact mul_lt_mul_of_pos_right htc hpos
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
  have hreal : ∀ l, l ≤ j → ∀ ρ x', Lat (Lz h) l x' → Rg h j κ0 l x' →
      Rg h j κ0 l (x' + Lz h ^ l • Pi.single ρ 1) → V l ρ (img h (base l) l x') ∈ G.carrier := by
    intro l hl ρ x' a1 a2 a3
    have := hW l hl ρ x' a1 a2 a3
    rw [hWa] at this
    exact this
  set V : ∀ l, Config N (MultiscaleAverages.nn h S.mT S.k l) := fun l =>
    MultiscaleAverages.Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) l
  have hreal : ∀ l, l ≤ j → ∀ ρ x', Lat (Lz h) l x' → Rg h j κ0 l x' →
      Rg h j κ0 l (x' + Lz h ^ l • Pi.single ρ 1) → V l ρ (img h (base l) l x') ∈ G.carrier := by
    intro l hl ρ x' a1 a2 a3
    have := hW l hl ρ x' a1 a2 a3
    rw [hWa] at this
    exact this
  -- the field `A'` of the level `l` and the agreement on the region
  have hlevel : ∀ l, l < j → ∃ A' : Fin 4 → Site (nn h S.mT S.k l) → Mat, (∀ ν z, A' ν z ∈ G.lie) ∧
      (∀ ν z, ‖A' ν z‖ ≤ Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹) ∧
      ∀ ν x, BoxGeometry.Lat (Lz h) l x → Rg h j κ0 l x → Rg h j κ0 l (x + Lz h ^ l • Pi.single ν 1) →
        Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) l ν (img h (base l) l x) =
          moveC oneC A' ν (img h (base l) l x) := by
    intro l hl
    set P : Fin 4 → Site (nn h S.mT S.k l) → Prop := fun ν z => ∃ x, BoxGeometry.Lat (Lz h) l x ∧
      Rg h j κ0 l x ∧ Rg h j κ0 l (x + Lz h ^ l • Pi.single ν 1) ∧ z = img h (base l) l x
    have hex : ∀ ν z, P ν z → ∃ A : Mat,
        Mpow h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) l ν z = expU (Complex.I • A) ∧
          ‖A‖ ≤ Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ∧ A ∈ G.lie := by
      rintro ν z ⟨x, hx, h1, h2, rfl⟩
      obtain ⟨A, hA, hAn⟩ := hlev' l hl.le ν x hx h1 h2
      have hq' : ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (one_le_pow₀ (by push_cast; linarith))
      have hA1 : ‖A‖ ≤ re := hAn.trans ((mul_le_of_le_one_right (by positivity) hq').trans hKre)
      have hAG : expU (Complex.I • A) ∈ G.carrier := by
        have := hreal l hl.le ν x hx h1 h2
        simp only [V, hcfg] at this
        rwa [hA] at this
      exact ⟨A, by rw [hcfg]; exact hA, hAn, hexl A hA1 hAG⟩
    refine ⟨fun ν z => if hz : P ν z then (hex ν z hz).choose else 0, fun ν z => ?_, fun ν z => ?_,
      fun ν x hx h1 h2 => ?_⟩
    · simp only
      split_ifs with hz
      · exact (hex ν z hz).choose_spec.2.2
      · exact G.zero_mem_lie
    · simp only
      split_ifs with hz
      · exact (hex ν z hz).choose_spec.2.1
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
  have hsucc : ∀ l, l < S.k → ∀ x' (w : Site (nn h S.mT S.k l)) (κ ν : Fin 4),
      (Bm (img h (base l) l x') h w ∨ Bp (img h (base l) l x') h κ w) →
      x' + Lz h ^ l • rep (img h (base l) l x') h w + Lz h ^ l • Pi.single ν 1 =
        x' + Lz h ^ l • rep (img h (base l) l x') h (w + unit _ ν) := fun l hlk x' w κ ν hw => by
    rw [StraightExtension.rep_succ (hn l hlk) hw ν, smul_add, add_assoc]
  -- the sites of a box as images of the region
  have himg : ∀ l x' (w : Site (nn h S.mT S.k l)), BoxGeometry.Lat (Lz h) l x' →
      w = img h (base l) l (x' + Lz h ^ l • rep (img h (base l) l x') h w) := fun l x' w hx' => by
    rw [← img_add (base l) hx', StraightExtension.ofs_rep]
  have hlatv : ∀ l x' (v : Fin 4 → ℤ), BoxGeometry.Lat (Lz h) l x' → BoxGeometry.Lat (Lz h) l (x' + Lz h ^ l • v) :=
    fun l x' v hx' σ => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (hx' σ).add (dvd_mul_right _ _)
  have hsucc : ∀ l, l < S.k → ∀ x' (w : Site (nn h S.mT S.k l)) (κ ν : Fin 4),
      (Bm (img h (base l) l x') h w ∨ Bp (img h (base l) l x') h κ w) →
      x' + Lz h ^ l • rep (img h (base l) l x') h w + Lz h ^ l • Pi.single ν 1 =
        x' + Lz h ^ l • rep (img h (base l) l x') h (w + unit _ ν) := fun l hlk x' w κ ν hw => by
    rw [StraightExtension.rep_succ (hn l hlk) hw ν, smul_add, add_assoc]
  -- the induction over the levels
  have key : ∀ l, l ≤ j → ∀ κ x', BoxGeometry.Lat (Lz h) l x' → Rg h j κ0 l x' →
      Rg h j κ0 l (x' + Lz h ^ l • Pi.single κ 1) →
      QLie.QGoodLie G h S.mT S.k (cfgX X) l κ (img h (base l) l x') := by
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
        obtain ⟨A', hA'l, hA'b, hA'eq⟩ := hlevel l (by omega)
        have hα'c : Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ c2f κ := by
          have hq' : ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (one_le_pow₀ (by push_cast; linarith))
          have : Ko * t' * ((((2 * h + 1 : ℕ) : ℝ)) ^ (j - l))⁻¹ ≤ Ko * t' :=
            mul_le_of_le_one_right (by positivity) hq'
          linarith [hc2le κ]
        refine ⟨?_, ?_⟩
        · rw [hup]
          refine hcgf κ oneC (fun _ _ => G.carrier.one_mem) (hn l hlk) (img h (base l) l x') 0 _ le_rfl
            (by positivity) (hc2f κ).le hα'c
            (fun μ' ν' z _ => by simp [LevelsBridge.plaq_oneC, CoreLean.SupportCont.hs_zero]) A' hA'l
            (fun ρ z _ => hA'b ρ z) _ (fun ν z hz hz' => ?_)
          rw [himg l x' z hx'l]
          refine hA'eq ν _ (hlatv l x' _ hx'l) (rg_box h1 h2 hz) ?_
          rw [hsucc l hlk x' z κ ν hz]
          exact rg_box h1 h2 hz'
        · intro ρ z hz hz'
          rw [hup] at hz hz'
          rw [himg l x' z hx'l]
          refine ih (by omega) ρ _ (hlatv l x' _ hx'l) (rg_box h1 h2 hz) ?_
          rw [hsucc l hlk x' z κ ρ hz]
          exact rg_box h1 h2 hz'
  have h0 := key j le_rfl κ0 0 (fun σ => dvd_zero _) (fun σ => by
      have : (0 : ℤ) ≤ if σ = κ0 ∨ σ = κ0 then Lz h ^ j else 0 := by
        split_ifs <;> [exact pow_nonneg (by unfold Lz; omega) _; exact le_rfl]
      simp only [Hw, sub_self, Int.zero_ediv, neg_zero, Pi.zero_apply]; exact ⟨le_rfl, by linarith⟩)
    (fun σ => by
      simp only [Hw, sub_self, Int.zero_ediv, neg_zero, add_zero, zero_add, Pi.smul_apply, smul_eq_mul]
      by_cases hσ : σ = κ0
      · subst hσ; simp; exact pow_nonneg (by unfold Lz; omega) _
      · simp [Pi.single_apply, hσ])
  have hi0 : img h (base j) j 0 = base j := by
    funext σ; simp [img, qt, ofs]
  rw [hi0] at h0
  exact h0

/-- Version with a bound on the whole sequence of levels. -/
theorem QGoodLie_of_region (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ →
      ∀ (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
        {j : ℕ} {y : Site NF} {κ : Fin 4}, (j, y, κ) ∈ QB S →
        ∀ {X : Form1 N NF} {t : ℝ}, 0 ≤ t → t < c → (∀ μ x, X μ x ∈ G.lie) →
        (∀ ρ (x : Fin 4 → ℤ), Rg (SequenceAverages.hS S) j κ 0 x →
          Rg (SequenceAverages.hS S) j κ 0 (x + Lz (SequenceAverages.hS S) ^ 0 • Pi.single ρ 1) →
            ‖X ρ (y + fun σ => (x σ : ZMod NF))‖ ≤ t * ((S.L : ℝ) ^ j)⁻¹) →
        QLie.QGoodLie G (SequenceAverages.hS S) S.mT S.k (cfgX X) j κ
          (SequenceAverages.crd S j (S.ef y)) := by
  obtain ⟨c, hc, hbound⟩ := QGoodLie_of_region_active h₀ hh₀ G hGc hN hG
  refine ⟨c, hc, ?_⟩
  intro S hSL hn
  exact hbound S hSL (fun l _ => hn l)

/-- The real cone condition at all layer bonds of a regular small field. -/
theorem QGoodLie_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁) (hXr : ∀ μ x, X μ x ∈ G.lie)
      (hαc : α₁ * S.L < c),
      ∀ c : SequenceIndex.LBond S, QLie.QGoodLie G (SequenceAverages.hS S) S.mT S.k (cfgX X) c.1.1 c.1.2.2
        (SequenceAverages.crd S c.1.1 c.1.2.1) := by
  obtain ⟨c, hc, hgood⟩ := QGoodLie_of_region h₀ hh₀ G hGc hN hG
  refine ⟨c, hc, ?_⟩
  intro S hSL hRM hn X α₁ hX hα0 hXr hαc cb
  obtain ⟨⟨j, t, κ⟩, hjk, ht, hend, hn1, hn2⟩ := cb
  obtain ⟨y, rfl⟩ : t ∈ Set.range (Lattices.emb (N := SequenceAverages.N0 S) S.L S.k S.mT) := by
    rw [range_emb S.Lpos (SequenceAverages.N0_eq S)]
    exact T_zero_of_mem S ht
  have hlat : InLat S.L j y := (inLat_iff S.Lpos (SequenceAverages.N0_eq S) y).2 ht
  have hq : (j, y, κ) ∈ QB S := by
    simp only [QB, mem_filter, mem_product, mem_range, mem_univ, true_and]
    refine ⟨⟨Nat.lt_succ_of_le hjk, trivial⟩, hlat, ht, ?_, hn1, ?_⟩ <;> rw [bend_eq_step] <;> assumption
  exact hgood S hSL hn hq (by positivity) hαc hXr
    (fun ρ x hx hx' => region_field S hRM hq hX hα0 ρ x hx hx')


/-- **`Q(e^{iX})` maps the `1`-forms with values in `𝔤` to functions on the bonds of the layers with values in `𝔤`**,
for a real small field on the torus (`QGoodLie_torus`, `QLie.Qcomp_mem_lie`). -/
theorem Qseq_mem_lie_torus (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM : 2 * (S.L : ℝ) ≤ RMS)
      (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ nn (SequenceAverages.hS S) S.mT S.k l)
      {X : Fin 4 → Site NF → Mat} {α₁ : ℝ} (hX : RegField S X α₁) (hα0 : 0 ≤ α₁) (hXr : ∀ μ x, X μ x ∈ G.lie)
      (hαc : α₁ * S.L < c) (J : Fin 4 → Site NF → Mat), (∀ ρ z, J ρ z ∈ G.lie) →
      ∀ cb : SequenceIndex.LBond S,
        SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) J cb ∈ G.lie := by
  obtain ⟨c, hc, hgood⟩ := QGoodLie_torus h₀ hh₀ G hGc hN hG
  refine ⟨c, hc, fun S hSL hRM hn X α₁ hX hα0 hXr hαc J hJ cb => ?_⟩
  subst hSL
  rw [SequenceAverages.Qseq_apply]
  exact QLie.Qcomp_mem_lie hG hGc (cfgX X) hJ cb.1.1 cb.2.1 _ _ (hgood S rfl hRM hn hX hα0 hXr hαc cb)

end SFBounds
end CoreLean

end
