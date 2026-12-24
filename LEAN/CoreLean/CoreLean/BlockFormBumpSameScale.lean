module

public import CoreLean.BlockFormBumpEntries
public import CoreLean.BlockFormBumpGradient
public import CoreLean.SFCovDischarge
public import CoreLean.SFConstraintBound
public import CoreLean.SFQReal

@[expose] public section

/-! The gauge transform of the actual same-scale averaging error. -/

namespace CoreLean
namespace BlockFormDirichlet
namespace LayerBump

open Lattices SequenceAverages SequenceIndex SFBounds MultiscaleAverages

variable (S : SeqDom) {N : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

private lemma ups_coord : ∀ (j : ℕ), j ≤ S.k →
    ∀ (y : Site (nn (hS S) S.mT S.k j)) (i : Fin 4),
      SFCov.ups (hS S) S.mT S.k j y i =
        ((S.L ^ j * (y i).val : ℕ) : ZMod (SequenceAverages.N0 S))
  | 0, _, y, i => by simp [SFCov.ups]
  | j + 1, hj, y, i => by
    have hp : j < S.k := by omega
    have hy : S.L * (y i).val < nn (hS S) S.mT S.k j := by
      rw [nn_succ _ _ _ _ hp, ← L_eq S]
      exact Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) S.Lpos
    have hu : (up (hS S) S.mT S.k j y i).val = S.L * (y i).val := by
      rw [up, ← L_eq S, ZMod.val_natCast, Nat.mod_eq_of_lt hy]
    change SFCov.ups (hS S) S.mT S.k j (up (hS S) S.mT S.k j y) i = _
    rw [ups_coord j (by omega), hu, pow_succ, Nat.mul_assoc]

/-- Lifting the coarse coordinate of a fine site on the coarse lattice
returns the original fine site. -/
lemma ups_crd_ef {j : ℕ} {x : Fine} (hj : j ≤ S.k) (hx : Blocks.InLat S.L j x) :
    SFCov.ups (hS S) S.mT S.k j (crd S j (S.ef x)) = x := by
  funext i
  rw [ups_coord S _ hj]
  have hinj := emb_injective (N := SequenceAverages.N0 S) (L := S.L) (k := S.k) (m := S.mT)
    S.Lpos (N0_eq S)
  have hinv : Function.invFun S.ef (S.ef x) = x := Function.leftInverse_invFun hinj _
  simp only [crd, hinv]
  have hN := NF_eq_mul S hj
  have hd := dvd_val_of_isMul (S := S)
    (show S.L ^ j ∣ SequenceAverages.N0 S by rw [hN]; exact dvd_mul_right _ _) (hx i)
  have hp : 0 < S.L ^ j := pow_pos S.Lpos _
  have hval : ((x i).val / S.L ^ j) < nn (hS S) S.mT S.k j := by
    rw [Nat.div_lt_iff_lt_mul hp, Nat.mul_comm, ← hN]
    exact ZMod.val_lt _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hval, Nat.mul_div_cancel' hd, ZMod.natCast_val,
    ZMod.cast_id', id_eq]

private lemma uC_eq (u : Fine → GLN) (b : LBond S) :
    SFCov.uC S u b = u (initialFine S b) := by
  unfold SFCov.uC
  rw [← ef_initialFine S b, ups_crd_ef S b.property.1 (initialFine_inLat S b)]

private lemma singleBump_gauge (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN) (c : LBond S)
    (Z : Mat) : singleBump S (U.gauge u) c (Ad (u (initialFine S c)) Z) =
      AdF1 u (singleBump S U c Z) := by
  funext i x
  obtain ⟨hchain, hend⟩ := transportPath_endpoints S c x
  change LatticePaths.endpt x (transportPath S c x) = initialFine S c at hend
  simp only [singleBump, AdF1, RegularAverages.hol_gauge U u _ _ hchain, hend, Ad_gauge, Ad_smul]

/-- Covariance of one same-scale entry follows from covariance of its row. -/
theorem sameScaleEntry_gauge_of_average (U : Config N (SequenceAverages.N0 S))
    (u : Fine → GLN) (b c : LBond S)
    (hQ : ∀ A : Form1 N (SequenceAverages.N0 S),
      Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (AdF1 u A) b =
        Ad (u (initialFine S b)) (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b))
    (Z : Mat) :
    sameScaleEntry S (U.gauge u) b c (Ad (u (initialFine S c)) Z) =
      Ad (u (initialFine S b)) (sameScaleEntry S U b c Z) := by
  classical
  have hentry : averagedBump S (U.gauge u) b c (Ad (u (initialFine S c)) Z) =
      Ad (u (initialFine S b)) (averagedBump S U b c Z) := by
    unfold averagedBump
    rw [singleBump_gauge, hQ]
  rw [sameScaleEntry_apply, sameScaleEntry_apply, Ad_sub, hentry]
  by_cases he : c = b
  · subst c
    simp
  · by_cases hs : c.scale = b.scale <;> simp [he, hs, Ad]

open scoped Matrix.Norms.L2Operator in
/-- Under the local conditions for covariance of the average, the same-scale
error transforms by conjugation at the initial sites of its two bonds. -/
theorem sameScaleEntry_gauge
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → GLN)
    (hu : ∀ x (X : Mat), ‖Ad (u x) X‖ ≤ 2 * ‖X‖)
    (hg : ∀ b : LBond S, SFCov.QGood1 (hS S) S.mT S.k U b.scale b.1.2.2
      (crd S b.scale b.1.2.1)) (b c : LBond S) (Z : Mat) :
    sameScaleEntry S (U.gauge u) b c (Ad (u (initialFine S c)) Z) =
      Ad (u (initialFine S b)) (sameScaleEntry S U b c Z) := by
  apply sameScaleEntry_gauge_of_average S U u b c _ Z
  intro A
  rw [SFCov.Qseq_gauge_loc S U u hu hn hg, uC_eq]

open RelativeAverage BoxGeometry SFBox AxialStraightLattice in
open scoped Matrix.Norms.L2Operator in
-- The local bounds are transferred across the equality of lattice ratios.
/-- The linear change in one averaging row when the logarithms are small on
its region. The smallness assumption is on the fine bonds of that region. -/
theorem Qat_diff_le_of_local_uniform_active (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
      ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
        {j : ℕ} {y : Site (SequenceAverages.N0 S)} {μ : Fin 4} (hq : (j, y, μ) ∈ QB S)
        (X : Form1 N (SequenceAverages.N0 S)) {ε : ℝ} (hε : 0 ≤ ε) (hεδ : ε ≤ δ),
      (∀ ρ (x : Fin 4 → ℤ), RegularAverages.InR (hS S) j μ μ 0 x →
        RegularAverages.InR (hS S) j μ μ 0 (x + Pi.single ρ 1) →
        ‖X ρ (y + fun σ => (x σ : ZMod (SequenceAverages.N0 S)))‖ ≤
          ε * ((S.L : ℝ) ^ j)⁻¹) →
      ∀ A : Form1 N (SequenceAverages.N0 S),
        ‖Qat S (cfgX X) A (j, y, μ) - Qat S oneC A (j, y, μ)‖ ≤
          C3 * ε * (((S.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ e ∈ Bq S j y μ, ‖A e.2 e.1‖ := by
  classical
  obtain ⟨c, Ko, C, hc, hKo, hC, hdiff⟩ :=
    LevelsBridge.qcomp_diff_active ((L - 1) / 2) G hGc hN (by omega)
  let g : ℝ := 4 * (L : ℝ) ^ 3 * C * Ko
  have hg : 0 ≤ g := by dsimp [g]; positivity
  let δ := min c (min (c / (Ko + 1)) (1 / (g + 1)))
  refine ⟨δ, 2 * g, lt_min hc (lt_min (by positivity) (by positivity)), by positivity, ?_⟩
  intro S hSL hn j y μ hq X ε hε hεδ hX A
  subst L
  rw [show (S.L - 1) / 2 = hS S from rfl] at hdiff
  have hεc : ε ≤ c := hεδ.trans (min_le_left _ _)
  have hεK : ε ≤ c / (Ko + 1) := hεδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKc : Ko * ε ≤ c := by
    have h := (le_div_iff₀ (by positivity : 0 < Ko + 1)).mp hεK
    nlinarith only [h, hε]
  have hεg : ε ≤ 1 / (g + 1) := hεδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hg1 : g * ε ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < g + 1)).mp hεg
    nlinarith only [h, hε]
  have hq' := hq
  simp only [QB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
    true_and] at hq'
  obtain ⟨hjk, hlat, -⟩ := hq'
  have hj : j ≤ S.k := by omega
  have hcfg : cfgX X = AverageHolo.moveC oneC X := by
    funext ρ z
    simp [cfgX, AverageHolo.moveC, oneC]
  let h := hS S
  let Lc : ℂ := ((2 * h + 1 : ℕ) : ℂ)
  let Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hLr : Lr = S.L := Lr_hS S
  have hw := hdiff S.mT S.k j μ hj hn (c0Of S hlat) X A ε (by
    intro ρ x _ hx hx'
    rw [baseOf_zero S hlat, img_zero S, Lr_hS S]
    exact hX ρ x hx (by simpa only [pow_zero, one_smul] using hx')) hε hεc hKc
  let base := LevelsBridge.baseOf h S.mT S.k (c0Of S hlat) j
  let F : Fin 4 → Site (nn h S.mT S.k j) → Mat :=
    Lc ^ j • (Qcomp h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) j A -
      Qcomp h S.mT S.k (fun _ => True) (fun W => LogM (W : Mat)) oneC j A)
  have hpoint := le_ell1 (f := fun x ν => ‖F ν (img h (base j) j x)‖)
    (fun _ _ => norm_nonneg _) (RB_top S j μ)
  rw [img_top S] at hpoint
  have hFj : F μ (base j) = Lc ^ j • (Qat S (cfgX X) A (j, y, μ) - Qat S oneC A (j, y, μ)) := by
    rw [Qat_eq S _ A hlat, Qat_eq S _ A hlat]
    rfl
  rw [hFj, norm_smul, norm_pow] at hpoint
  have hLc : ‖Lc‖ = S.L := by rw [← hLr]; simp only [Lc, Lr, Complex.norm_natCast]
  rw [hLc] at hpoint
  rw [← hcfg, baseOf_zero S hlat] at hw
  simp only [img_zero S] at hw
  change (S.L : ℝ) ^ j * _ ≤ ell1 h j μ j (fun x ν => ‖F ν (img h (base j) j x)‖)
    at hpoint
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsum : ∑ l ∈ Finset.range j, 8 * Lr ^ 3 * C * (Ko * ε * (Lr ^ (j - l))⁻¹) ≤
      g * ε := by
    calc
      _ = (8 * Lr ^ 3 * C * Ko * ε) * ∑ l ∈ Finset.range j, (Lr ^ (j - l))⁻¹ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (8 * Lr ^ 3 * C * Ko * ε) * (1 / 2) := by
        rw [hLr]
        exact mul_le_mul_of_nonneg_left (geom_inv_le hL3 j) (by positivity)
      _ = _ := by rw [hLr]; dsimp [g]; ring
  have hexp : Real.exp (∑ l ∈ Finset.range j, 8 * Lr ^ 3 * C *
      (Ko * ε * (Lr ^ (j - l))⁻¹)) - 1 ≤ 2 * g * ε := by
    calc
      _ ≤ Real.exp (g * ε) - 1 := sub_le_sub_right (Real.exp_le_exp.2 hsum) _
      _ ≤ 2 * (g * ε) := exp_sub_one_le_two_mul' (by positivity) hg1
      _ = _ := by ring
  have hpow : ((Lr ^ 3)⁻¹) ^ j = (((S.L : ℝ) ^ j) ^ 3)⁻¹ := by
    rw [hLr, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm, inv_pow]
  change _ ≤ (Real.exp (∑ l ∈ Finset.range j, 8 * Lr ^ 3 * C *
      (Ko * ε * (Lr ^ (j - l))⁻¹)) - 1) * (((Lr ^ 3)⁻¹) ^ j * _) at hw
  rw [hpow] at hw
  have hsumA := ell1_le_Bq S hq (fun ρ z => ‖A ρ z‖) (fun _ _ => norm_nonneg _)
  have hbound := hpoint.trans (hw.trans (mul_le_mul hexp
    (mul_le_mul_of_nonneg_left hsumA (by positivity))
    (mul_nonneg (by positivity) (ell1_nonneg fun _ _ => norm_nonneg _)) (by positivity)))
  rw [← le_div_iff₀' (by positivity : 0 < (S.L : ℝ) ^ j)] at hbound
  refine hbound.trans (le_of_eq ?_)
  field_simp
  <;> ring

open RelativeAverage BoxGeometry SFBox AxialStraightLattice in
open scoped Matrix.Norms.L2Operator in
/-- Version with a bound on the whole sequence of levels. -/
theorem Qat_diff_le_of_local_uniform (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
      ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
        {j : ℕ} {y : Site (SequenceAverages.N0 S)} {μ : Fin 4} (hq : (j, y, μ) ∈ QB S)
        (X : Form1 N (SequenceAverages.N0 S)) {ε : ℝ} (hε : 0 ≤ ε) (hεδ : ε ≤ δ),
      (∀ ρ (x : Fin 4 → ℤ), RegularAverages.InR (hS S) j μ μ 0 x →
        RegularAverages.InR (hS S) j μ μ 0 (x + Pi.single ρ 1) →
        ‖X ρ (y + fun σ => (x σ : ZMod (SequenceAverages.N0 S)))‖ ≤
          ε * ((S.L : ℝ) ^ j)⁻¹) →
      ∀ A : Form1 N (SequenceAverages.N0 S),
        ‖Qat S (cfgX X) A (j, y, μ) - Qat S oneC A (j, y, μ)‖ ≤
          C3 * ε * (((S.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ e ∈ Bq S j y μ, ‖A e.2 e.1‖ := by
  obtain ⟨δ, C3, hδ, hC3, hbound⟩ := Qat_diff_le_of_local_uniform_active G hGc hN L hL₀
  refine ⟨δ, C3, hδ, hC3, ?_⟩
  intro S hSL hn
  exact hbound S hSL (fun l _ => hn l)

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
theorem Qat_diff_le_of_local (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
      ∀ (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
        {j : ℕ} {y : Fine} {μ : Fin 4} (hq : (j, y, μ) ∈ QB S)
        (X : Form1 N (SequenceAverages.N0 S)) {ε : ℝ} (hε : 0 ≤ ε) (hεδ : ε ≤ δ),
      (∀ ρ (x : Fin 4 → ℤ), RegularAverages.InR (hS S) j μ μ 0 x →
        RegularAverages.InR (hS S) j μ μ 0 (x + Pi.single ρ 1) →
        ‖X ρ (y + fun σ => (x σ : ZMod (SequenceAverages.N0 S)))‖ ≤
          ε * ((S.L : ℝ) ^ j)⁻¹) →
      ∀ A : Form1 N (SequenceAverages.N0 S),
        ‖Qat S (cfgX X) A (j, y, μ) - Qat S oneC A (j, y, μ)‖ ≤
          C3 * ε * (((S.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ e ∈ Bq S j y μ, ‖A e.2 e.1‖ := by
  obtain ⟨δ, C3, hδ, hC3, h⟩ := Qat_diff_le_of_local_uniform G hGc hN S.L S.three_le_L
  exact ⟨δ, C3, hδ, hC3, h S rfl⟩

lemma Qat_congr_config_active
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {U V : Config N (SequenceAverages.N0 S)} (A : Form1 N (SequenceAverages.N0 S))
    {j : ℕ} {y : Fine} {μ : Fin 4} (hq : (j, y, μ) ∈ QB S)
    (hUV : ∀ e ∈ Bq S j y μ, U e.2 e.1 = V e.2 e.1) :
    Qat S U A (j, y, μ) = Qat S V A (j, y, μ) := by
  classical
  have hq' := hq
  simp only [QB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
    true_and] at hq'
  obtain ⟨hjk, hlat, -⟩ := hq'
  have hj : j ≤ S.k := by omega
  rw [Qat_eq S U A hlat, Qat_eq S V A hlat, ← crd_ef S hj hlat]
  have hn₂ (l : ℕ) : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k l := by
    unfold nn
    have hpow := Nat.le_self_pow (show S.mT + (S.k - l) ≠ 0 by have := S.one_le_mT; omega) (2 * hS S + 1)
    omega
  apply SFLocality.Qcomp_local_small_dims hn₂ U V A
  refine coneB_Xc_active S hn hq fun i x hx hx' => ?_
  exact hUV (x, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hx'⟩)

/-- Version with a bound on the whole sequence of levels. -/
lemma Qat_congr_config
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    {U V : Config N (SequenceAverages.N0 S)} (A : Form1 N (SequenceAverages.N0 S))
    {j : ℕ} {y : Fine} {μ : Fin 4} (hq : (j, y, μ) ∈ QB S)
    (hUV : ∀ e ∈ Bq S j y μ, U e.2 e.1 = V e.2 e.1) :
    Qat S U A (j, y, μ) = Qat S V A (j, y, μ) := by
  exact Qat_congr_config_active S (fun l _ => hn l) A hq hUV

open RelativeAverage RegularAverages SFLocal SFBox AxialStraightLattice in
open scoped Matrix.Norms.L2Operator in
lemma exists_config_log_of_box {j : ℕ} {y : Fine} {μ : Fin 4}
    (hq : (j, y, μ) ∈ QB S) (U : Config N (SequenceAverages.N0 S)) {ε : ℝ}
    (hlog : ∀ e ∈ Bq S j y μ, ∃ X : Mat, U e.2 e.1 = expU (Complex.I • X) ∧
      ‖X‖ ≤ ε * ((S.L : ℝ) ^ j)⁻¹) :
    ∃ X : Form1 N (SequenceAverages.N0 S),
      (∀ e ∈ Bq S j y μ, U e.2 e.1 = cfgX X e.2 e.1 ∧ ‖X e.2 e.1‖ ≤ ε * ((S.L : ℝ) ^ j)⁻¹) ∧
      (∀ e : Fine × Fin 4, e ∉ Bq S j y μ → X e.2 e.1 = 0) ∧
      (∀ i (x : Fin 4 → ℤ), Rg (hS S) j μ 0 x →
        Rg (hS S) j μ 0 (x + Lz (hS S) ^ 0 • Pi.single i 1) →
        ‖X i (y + fun σ => (x σ : ZMod (SequenceAverages.N0 S)))‖ ≤ ε * ((S.L : ℝ) ^ j)⁻¹) := by
  classical
  let X (i : Fin 4) (x : Fine) : Mat :=
    if h : (x, i) ∈ Bq S j y μ then (hlog (x, i) h).choose else 0
  have hX (e : Fine × Fin 4) (he : e ∈ Bq S j y μ) :
      U e.2 e.1 = cfgX X e.2 e.1 ∧ ‖X e.2 e.1‖ ≤ ε * ((S.L : ℝ) ^ j)⁻¹ := by
    rcases e with ⟨x, i⟩
    simpa only [cfgX, X, dite_eq_left he] using (hlog (x, i) he).choose_spec
  refine ⟨X, hX, fun e he => ?_, fun i x hx hx' => ?_⟩
  · rcases e with ⟨x, i⟩
    simp [X, he]
  · apply (hX (y + fun σ => (x σ : ZMod (SequenceAverages.N0 S)), i) ?_).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, region_Xc S hq x hx, ?_⟩
    rw [← cast_add_single S]
    exact region_Xc S hq _ hx'

open RelativeAverage SFLocal SFBox in
open scoped Matrix.Norms.L2Operator in
/-- The local averaging comparison uses the logarithms of an arbitrary
configuration on the bonds of the averaging box. -/
theorem Qat_diff_le_of_box_logs_uniform_active (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
      ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
        {j : ℕ} {y : Site (SequenceAverages.N0 S)} {μ : Fin 4}, (j, y, μ) ∈ QB S →
        ∀ (U : Config N (SequenceAverages.N0 S)) {ε : ℝ}, 0 ≤ ε → ε ≤ δ →
        (∀ e ∈ Bq S j y μ, ∃ X : Mat, U e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ ε * ((S.L : ℝ) ^ j)⁻¹) →
        ∀ A : Form1 N (SequenceAverages.N0 S),
          ‖Qat S U A (j, y, μ) - Qat S oneC A (j, y, μ)‖ ≤
            C3 * ε * (((S.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ e ∈ Bq S j y μ, ‖A e.2 e.1‖ := by
  obtain ⟨δ, C3, hδ, hC3, hdiff⟩ := Qat_diff_le_of_local_uniform_active G hGc hN L hL₀
  refine ⟨δ, C3, hδ, hC3, ?_⟩
  intro S hSL hn j y μ hq U ε hε hεδ hlog A
  obtain ⟨X, hX, _, hnorm⟩ := exists_config_log_of_box S hq U hlog
  rw [Qat_congr_config_active S hn A hq fun e he => (hX e he).1]
  exact hdiff S hSL hn hq X hε hεδ
    (fun i x hx hx' => hnorm i x hx (by simpa only [pow_zero, one_smul] using hx')) A

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
/-- Version with a bound on the whole sequence of levels. -/
theorem Qat_diff_le_of_box_logs_uniform (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
      ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
        {j : ℕ} {y : Site (SequenceAverages.N0 S)} {μ : Fin 4}, (j, y, μ) ∈ QB S →
        ∀ (U : Config N (SequenceAverages.N0 S)) {ε : ℝ}, 0 ≤ ε → ε ≤ δ →
        (∀ e ∈ Bq S j y μ, ∃ X : Mat, U e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ ε * ((S.L : ℝ) ^ j)⁻¹) →
        ∀ A : Form1 N (SequenceAverages.N0 S),
          ‖Qat S U A (j, y, μ) - Qat S oneC A (j, y, μ)‖ ≤
            C3 * ε * (((S.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ e ∈ Bq S j y μ, ‖A e.2 e.1‖ := by
  obtain ⟨δ, C3, hδ, hC3, hbound⟩ := Qat_diff_le_of_box_logs_uniform_active G hGc hN L hL₀
  refine ⟨δ, C3, hδ, hC3, ?_⟩
  intro S hSL hn
  exact hbound S hSL (fun l _ => hn l)

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
theorem Qat_diff_le_of_box_logs (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) :
    ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
      ∀ (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
        {j : ℕ} {y : Fine} {μ : Fin 4}, (j, y, μ) ∈ QB S →
        ∀ (U : Config N (SequenceAverages.N0 S)) {ε : ℝ}, 0 ≤ ε → ε ≤ δ →
        (∀ e ∈ Bq S j y μ, ∃ X : Mat, U e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ ε * ((S.L : ℝ) ^ j)⁻¹) →
        ∀ A : Form1 N (SequenceAverages.N0 S),
          ‖Qat S U A (j, y, μ) - Qat S oneC A (j, y, μ)‖ ≤
            C3 * ε * (((S.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ e ∈ Bq S j y μ, ‖A e.2 e.1‖ := by
  obtain ⟨δ, C3, hδ, hC3, h⟩ := Qat_diff_le_of_box_logs_uniform G hGc hN S.L S.three_le_L
  exact ⟨δ, C3, hδ, hC3, h S rfl⟩

open SFBox in
open scoped Matrix.Norms.L2Operator in
/-- Averaging covariance at one bond follows from small logarithms in the
transformed gauge on the averaging box of that bond. -/
theorem Qseq_gauge_of_box_logs_uniform_active [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hN : 1 ≤ N) (L : ℕ) (hL₀ : 3 ≤ L) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)) (b : LBond S)
      (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.carrier) → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ δ →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ ε * ((S.L : ℝ) ^ b.scale)⁻¹) →
      ∀ A : Form1 N (SequenceAverages.N0 S),
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (AdF1 u A) b =
          Ad (u (initialFine S b)) (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b) := by
  obtain ⟨δ, hδ, hgood⟩ := QGood1_of_region_active ((L - 1) / 2) (by omega) G hGc hN
  refine ⟨δ, hδ, ?_⟩
  intro S hSL hn U b u hu ε hε hεδ hbox A
  subst L
  obtain ⟨X, hX, _, hnorm⟩ := exists_config_log_of_box S (rowIndex_mem S b) (U.gauge u) hbox
  let V := cfgX X
  let v (x : Site (SequenceAverages.N0 S)) := (u x)⁻¹
  have hv (x : Site (SequenceAverages.N0 S)) (Z : Mat) : ‖Ad (v x) Z‖ ≤ 2 * ‖Z‖ := by
    rw [SupportCont.opNorm_Ad_unitary (G.unitary _ (G.carrier.inv_mem (hu x)))]
    linarith [norm_nonneg Z]
  have hV := hgood S rfl hn (rowIndex_mem S b) hε hεδ hnorm
  change SFCov.QGood1 (hS S) S.mT S.k V b.scale b.1.2.2
    (crd S b.scale (S.ef (initialFine S b))) at hV
  rw [ef_initialFine S b] at hV
  have hA : AdF1 v (AdF1 u A) = A := by
    funext i x
    exact Ad_inv_Ad (u x) (A i x)
  have hVU (e : Site (SequenceAverages.N0 S) × Fin 4) (he : e ∈ Bq S b.scale (initialFine S b) b.1.2.2) :
      (V.gauge v) e.2 e.1 = U e.2 e.1 := by
    change v e.1 * cfgX X e.2 e.1 * (v (e.1 + unit _ e.2))⁻¹ = _
    rw [← (hX e he).1]
    simp only [v, Config.gauge, inv_inv]
    group
  let Q (W : Config N (SequenceAverages.N0 S)) :=
    Qseq S (fun _ => True) (fun W => LogM (W : Mat)) W
  have hc : Q (V.gauge v) (AdF1 v (AdF1 u A)) b =
      Ad (SFCov.uC S v b) (Q V (AdF1 u A) b) :=
    SFCov.Qcomp_gauge_at1_active (hS S) S.mT S.k hn V v hv (AdF1 u A)
      b.scale b.property.1 b.1.2.2 (crd S b.scale b.1.2.1) hV
  rw [hA, uC_eq] at hc
  have hl : Q (V.gauge v) A b = Q U A b := by
    dsimp only [Q]
    rw [qseq_rowIndex, qseq_rowIndex]
    exact Qat_congr_config_active S hn A (rowIndex_mem S b) hVU
  have hr : Q (U.gauge u) (AdF1 u A) b = Q V (AdF1 u A) b := by
    dsimp only [Q]
    rw [qseq_rowIndex, qseq_rowIndex]
    exact Qat_congr_config_active S hn (AdF1 u A) (rowIndex_mem S b) fun e he => (hX e he).1
  rw [hl, ← hr] at hc
  change Q (U.gauge u) (AdF1 u A) b = Ad (u (initialFine S b)) (Q U A b)
  rw [hc, ← Ad_mul]
  simp [v, Ad]

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
/-- Version with a bound on the whole sequence of levels. -/
theorem Qseq_gauge_of_box_logs_uniform [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hN : 1 ≤ N) (L : ℕ) (hL₀ : 3 ≤ L) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)) (b : LBond S)
      (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.carrier) → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ δ →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ ε * ((S.L : ℝ) ^ b.scale)⁻¹) →
      ∀ A : Form1 N (SequenceAverages.N0 S),
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (AdF1 u A) b =
          Ad (u (initialFine S b)) (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b) := by
  obtain ⟨δ, hδ, hbound⟩ := Qseq_gauge_of_box_logs_uniform_active G hGc hN L hL₀
  refine ⟨δ, hδ, ?_⟩
  intro S hSL hn
  exact hbound S hSL (fun l _ => hn l)

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
theorem Qseq_gauge_of_box_logs [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hN : 1 ≤ N) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)) (b : LBond S)
      (u : Fine → GLN), (∀ x, u x ∈ G.carrier) → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ δ →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ ε * ((S.L : ℝ) ^ b.scale)⁻¹) →
      ∀ A : Form1 N (SequenceAverages.N0 S),
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (AdF1 u A) b =
          Ad (u (initialFine S b)) (Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b) := by
  obtain ⟨δ, hδ, h⟩ := Qseq_gauge_of_box_logs_uniform G hGc hN S.L S.three_le_L
  exact ⟨δ, hδ, h S rfl⟩

open SFBox in
open scoped Matrix.Norms.L2Operator in
/-- The average at a layer bond takes real forms to the real Lie algebra
when a group-valued local gauge has small logarithms on the averaging box. -/
theorem Qseq_mem_lie_of_box_logs_uniform_active [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (L : ℕ) (hL₀ : 3 ≤ L) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ (b : LBond S) (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.carrier) → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ δ →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ ε * ((S.L : ℝ) ^ b.scale)⁻¹) →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b ∈ G.lie := by
  classical
  obtain ⟨d, hd, hgood⟩ := QGoodLie_of_region_active ((L - 1) / 2) (by omega)
    G hGc (NeZero.pos N) hG
  obtain ⟨dg, hdg, hcov⟩ := Qseq_gauge_of_box_logs_uniform_active G hGc (NeZero.pos N) L hL₀
  obtain ⟨r, hr, hreal⟩ := exp_lie_of_mem G hGc
  refine ⟨min (d / 2) (min dg r), lt_min (by positivity) (lt_min hdg hr), ?_⟩
  intro S hSL hn U hU b u hu ε hε hεδ hbox A hA
  subst L
  have hV : LatticeKappa.IsGField G (U.gauge u) := fun i x =>
    G.carrier.mul_mem (G.carrier.mul_mem (hu x) (hU i x)) (G.carrier.inv_mem (hu (x + unit _ i)))
  obtain ⟨X, hX, hzero, hnorm⟩ := exists_config_log_of_box S (rowIndex_mem S b) (U.gauge u) hbox
  have hrX (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : X i x ∈ G.lie := by
    by_cases he : (x, i) ∈ Bq S b.scale (initialFine S b) b.1.2.2
    · obtain ⟨heq, hbound⟩ := hX (x, i) he
      have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
      refine hreal (X i x) (hbound.trans ?_) ?_
      · refine (mul_le_of_le_one_right hε (inv_le_one_of_one_le₀ (one_le_pow₀ hL))).trans ?_
        exact hεδ.trans ((min_le_right _ _).trans (min_le_right _ _))
      · change cfgX X i x ∈ G.carrier
        rw [← heq]
        exact hV i x
    · rw [hzero (x, i) he]
      exact G.zero_mem_lie
  have hεd : ε < d := (hεδ.trans (min_le_left _ _)).trans_lt (by linarith)
  have hg := hgood S rfl hn (rowIndex_mem S b) hε hεd hrX hnorm
  change QLie.QGoodLie G (hS S) S.mT S.k (cfgX X) b.scale b.1.2.2
    (crd S b.scale (S.ef (initialFine S b))) at hg
  rw [ef_initialFine S b] at hg
  have hAr (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : AdF1 u A i x ∈ G.lie :=
    GaugeGroup.Ad_mem_lie (hu x) (hA i x)
  have hq : Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) (AdF1 u A) b ∈ G.lie := by
    rw [Qseq_apply]
    exact QLie.Qcomp_mem_lie hG hGc (cfgX X) hAr b.scale b.property.1 _ _ hg
  have hqeq : Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u) (AdF1 u A) b =
      Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (cfgX X) (AdF1 u A) b := by
    rw [qseq_rowIndex, qseq_rowIndex]
    exact Qat_congr_config_active S hn (AdF1 u A) (rowIndex_mem S b) fun e he => (hX e he).1
  rw [← hqeq, hcov S rfl hn U b u hu hε (hεδ.trans ((min_le_right _ _).trans (min_le_left _ _))) hbox A] at hq
  have he := GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (hu (initialFine S b))) hq
  rwa [Ad_inv_Ad] at he

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
/-- Version with a bound on the whole sequence of levels. -/
theorem Qseq_mem_lie_of_box_logs_uniform [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (L : ℕ) (hL₀ : 3 ≤ L) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ (b : LBond S) (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.carrier) → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ δ →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ ε * ((S.L : ℝ) ^ b.scale)⁻¹) →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b ∈ G.lie := by
  obtain ⟨δ, hδ, hbound⟩ := Qseq_mem_lie_of_box_logs_uniform_active G hGc hG L hL₀
  refine ⟨δ, hδ, ?_⟩
  intro S hSL hn
  exact hbound S hSL (fun l _ => hn l)

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
theorem Qseq_mem_lie_of_box_logs [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ (b : LBond S) (u : Fine → GLN), (∀ x, u x ∈ G.carrier) → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ δ →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ ε * ((S.L : ℝ) ^ b.scale)⁻¹) →
      ∀ A : Form1 N (SequenceAverages.N0 S), (∀ i x, A i x ∈ G.lie) →
        Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U A b ∈ G.lie := by
  obtain ⟨δ, hδ, h⟩ := Qseq_mem_lie_of_box_logs_uniform G hGc hG S.L S.three_le_L
  exact ⟨δ, hδ, h S rfl⟩

private lemma transportPath_length_le (c : LBond S) (hc : 0 < c.scale) {i : Fin 4} {x : Fine}
    (hφ : coefficient S c i x ≠ 0) : (transportPath S c x).length ≤ 6 * S.L ^ c.scale := by
  rw [transportPath_length]
  change (∑ κ : Fin 4, (displacement S c x κ).natAbs) ≤ 6 * S.L ^ c.scale
  have hh (κ : Fin 4) := displacement_bound S c hc.ne' hφ κ
  rw [Fin.sum_univ_four]
  have h₀ := hh 0
  have h₁ := hh 1
  have h₂ := hh 2
  have h₃ := hh 3
  omega

open scoped Matrix.Norms.L2Operator in
/-- Summing the adjoint perturbation bounds over a path gives its holonomy bound. -/
theorem norm_Ad_hol_sub_le {G : GaugeGroup N} (U : Config N (SequenceAverages.N0 S))
    (hU : LatticeKappa.IsGField G U) {δ : ℝ} (hδ : δ ≤ 1 / 32)
    (Z : Mat) (γ : List (Bond (SequenceAverages.N0 S)))
    (hγ : ∀ b ∈ γ, ∃ X : Mat, U.val b = expU (Complex.I • X) ∧ ‖X‖ ≤ δ) :
    ‖Ad (U.hol γ) Z - Z‖ ≤ γ.length * (6 * δ * ‖Z‖) := by
  induction γ with
  | nil => simp [Config.hol, Ad]
  | cons b γ ih =>
    obtain ⟨X, hX, hnorm⟩ := hγ b (by simp)
    have hb := (norm_Ad_exp_sub_le (hnorm.trans hδ) Z).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm (by norm_num)) (norm_nonneg _))
    have ht := ih (fun b' hb' => hγ b' (List.mem_cons_of_mem _ hb'))
    have hunit := G.unitary _ (hU.val_mem b)
    rw [LatticePaths.hol_cons, Ad_mul]
    have he : Ad (U.val b) (Ad (U.hol γ) Z) - Z =
        Ad (U.val b) (Ad (U.hol γ) Z - Z) + (Ad (U.val b) Z - Z) := by
      rw [Ad_sub]
      abel
    rw [he]
    calc
      _ ≤ ‖Ad (U.val b) (Ad (U.hol γ) Z - Z)‖ + ‖Ad (U.val b) Z - Z‖ := norm_add_le _ _
      _ ≤ γ.length * (6 * δ * ‖Z‖) + 6 * δ * ‖Z‖ := by
        rw [SupportCont.opNorm_Ad_unitary hunit, hX]
        exact add_le_add ht hb
      _ = _ := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

open scoped Matrix.Norms.L2Operator in
/-- A bump transport differs from the identity by `36 ε` in adjoint operator
norm if the logarithms along its path are bounded by `ε L^{-j}`. -/
theorem transportPath_Ad_sub_le {G : GaugeGroup N} (U : Config N (SequenceAverages.N0 S))
    (hU : LatticeKappa.IsGField G U) {ε : ℝ} (hε : 0 ≤ ε) (hle : ε ≤ 1 / 32)
    (c : LBond S) (hc : 0 < c.scale) {i : Fin 4} {x : Fine} (hφ : coefficient S c i x ≠ 0)
    (hpath : ∀ b ∈ transportPath S c x, ∃ X : Mat, U.val b = expU (Complex.I • X) ∧
      ‖X‖ ≤ ε * ((S.L : ℝ) ^ c.scale)⁻¹) (Z : Mat) :
    ‖Ad (U.hol (transportPath S c x)) Z - Z‖ ≤ 36 * ε * ‖Z‖ := by
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hp : (0 : ℝ) < (S.L : ℝ) ^ c.scale := pow_pos (by linarith) _
  have hδ : ε * ((S.L : ℝ) ^ c.scale)⁻¹ ≤ 1 / 32 := by
    calc
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ hL)) hε
      _ ≤ _ := by simpa using hle
  refine (norm_Ad_hol_sub_le S U hU hδ Z _ hpath).trans ?_
  calc
    _ ≤ (6 * (S.L : ℝ) ^ c.scale) * (6 * (ε * ((S.L : ℝ) ^ c.scale)⁻¹) * ‖Z‖) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast transportPath_length_le S c hc hφ)
        (by positivity)
    _ = _ := by field_simp; ring

open scoped Matrix.Norms.L2Operator in
private lemma row_bump_mass_le (b c : LBond S) (A : Form1 N (SequenceAverages.N0 S))
    {t : ℝ} (ht : 0 ≤ t)
    (hzero : ∀ i x, coefficient S c i x = 0 → A i x = 0)
    (hbound : ∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
      coefficient S c e.2 e.1 ≠ 0 → ‖A e.2 e.1‖ ≤ t) :
    (∑ e ∈ Bq S b.scale (initialFine S b) b.1.2.2, ‖A e.2 e.1‖) ≤
      ((S.L : ℝ) ^ c.scale) ^ 4 * t := by
  classical
  let B := Bq S b.scale (initialFine S b) b.1.2.2
  let B' := B.filter (fun e => coefficient S c e.2 e.1 ≠ 0)
  have hcard : B'.card ≤ (S.L ^ c.scale) ^ 4 := by
    refine (Finset.card_le_card_of_injOn (fun e : Fine × Fin 4 => e.swap) ?_ ?_).trans
      (bumpSupport_card S c)
    · intro e he
      exact (mem_bumpSupport S).mpr (Finset.mem_filter.mp he).2
    · exact Prod.swap_injective.injOn
  have hsum : ∑ e ∈ B', ‖A e.2 e.1‖ = ∑ e ∈ B, ‖A e.2 e.1‖ := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun e he hm => ?_
    have hz : coefficient S c e.2 e.1 = 0 := by
      by_contra h
      exact hm (Finset.mem_filter.mpr ⟨he, h⟩)
    rw [hzero _ _ hz, norm_zero]
  rw [← hsum]
  calc
    _ ≤ ∑ _ ∈ B', t := Finset.sum_le_sum fun e he =>
      hbound e (Finset.mem_filter.mp he).1 (Finset.mem_filter.mp he).2
    _ = (B'.card : ℝ) * t := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) ht

open RelativeAverage in
open scoped Matrix.Norms.L2Operator in
/-- The same-scale entry can be compared with a fixed adjoint transport on
the bump. On the diagonal the comparison transport must act as the identity. -/
theorem sameScaleEntry_bound_of_reference {G : GaugeGroup N}
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (b c : LBond S) (hs : c.scale = b.scale)
    {C3 ε K : ℝ} (hC3 : 0 ≤ C3) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hQ : ∀ A : Form1 N (SequenceAverages.N0 S),
      ‖Qat S U A (rowIndex S b) - Qat S oneC A (rowIndex S b)‖ ≤
        C3 * ε * (((S.L : ℝ) ^ b.scale) ^ 4)⁻¹ *
          ∑ e ∈ Bq S b.scale (initialFine S b) b.1.2.2, ‖A e.2 e.1‖)
    (T : GLN) (hT : c = b → T = 1) (Z : Mat)
    (hpath : ∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
      coefficient S c e.2 e.1 ≠ 0 →
        ‖Ad (U.hol (transportPath S c e.1)) Z - Ad T Z‖ ≤ K * ε * ‖Z‖) :
    ‖sameScaleEntry S U b c Z‖ ≤ (C3 + 2 * K) * ε * 1280 * ‖Z‖ := by
  classical
  let A := singleBump S U c Z
  let D : Form1 N (SequenceAverages.N0 S) := fun i x => (coefficient S c i x : ℂ) • Ad T Z
  let Q (V : Config N (SequenceAverages.N0 S)) :=
    Qseq S (fun _ => True) (fun W => LogM (W : Mat)) V
  let B := Bq S b.scale (initialFine S b) b.1.2.2
  let r := ((S.L : ℝ) ^ b.scale) ^ 4
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hr : 0 < r := pow_pos (pow_pos hL _) _
  have hφ (i : Fin 4) (x : Fine) : ‖(coefficient S c i x : ℂ)‖ ≤ 1280 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (coefficient_le S c i x).trans (by norm_num)
  have hmassA : ∑ e ∈ B, ‖A e.2 e.1‖ ≤ r * (1280 * ‖Z‖) := by
    unfold r
    rw [← hs]
    apply row_bump_mass_le S b c A (by positivity)
    · intro i x hz
      simp [A, singleBump, hz]
    · intro e _ _
      have hu := G.unitary _ (hU.hol_mem (transportPath S c e.1))
      change ‖(coefficient S c e.2 e.1 : ℂ) • Ad (U.hol (transportPath S c e.1)) Z‖ ≤ _
      rw [norm_smul, SupportCont.opNorm_Ad_unitary hu]
      exact mul_le_mul_of_nonneg_right (hφ _ _) (norm_nonneg _)
  have hmassD : ∑ e ∈ B, ‖(A - D) e.2 e.1‖ ≤ r * (1280 * (K * ε * ‖Z‖)) := by
    unfold r
    rw [← hs]
    apply row_bump_mass_le S b c (A - D) (by positivity)
    · intro i x hz
      simp [A, D, singleBump, hz]
    · intro e he hz
      change ‖(coefficient S c e.2 e.1 : ℂ) • Ad (U.hol (transportPath S c e.1)) Z -
        (coefficient S c e.2 e.1 : ℂ) • Ad T Z‖ ≤ _
      rw [← smul_sub, norm_smul]
      exact mul_le_mul (hφ _ _) (hpath e he hz) (norm_nonneg _) (by norm_num)
  have hfirst : ‖Q U A b - Q oneC A b‖ ≤ C3 * ε * (1280 * ‖Z‖) := by
    dsimp only [Q]
    rw [qseq_rowIndex, qseq_rowIndex]
    refine (hQ A).trans ((mul_le_mul_of_nonneg_left hmassA (by positivity)).trans ?_)
    change C3 * ε * r⁻¹ * (r * (1280 * ‖Z‖)) ≤ _
    calc
      _ = C3 * ε * (r⁻¹ * r) * (1280 * ‖Z‖) := by ring
      _ ≤ _ := by rw [inv_mul_cancel₀ hr.ne', mul_one]
  have hsecond : ‖Q oneC (A - D) b‖ ≤ 2 * (1280 * (K * ε * ‖Z‖)) := by
    dsimp only [Q]
    rw [qseq_rowIndex]
    have hflat := Qat_one_le_active S (A - D) (rowIndex_mem S b) hn
    change ‖Qat S oneC (A - D) (rowIndex S b)‖ ≤ 2 * r⁻¹ * ∑ e ∈ B, ‖(A - D) e.2 e.1‖ at hflat
    refine hflat.trans ((mul_le_mul_of_nonneg_left hmassD (by positivity)).trans ?_)
    change 2 * r⁻¹ * (r * (1280 * (K * ε * ‖Z‖))) ≤ _
    calc
      _ = 2 * (r⁻¹ * r) * (1280 * (K * ε * ‖Z‖)) := by ring
      _ ≤ _ := by rw [inv_mul_cancel₀ hr.ne', mul_one]
  have hcal : sameScaleEntry S U b c Z = (Q U A b - Q oneC A b) + Q oneC (A - D) b := by
    rw [sameScaleEntry_apply, ite_eq_left hs]
    change Q U A b - (if c = b then Z else 0) = _
    have hf : Q oneC D b = if c = b then Z else 0 := by
      have e : Q oneC D b = if c = b then Ad T Z else 0 := by
        simpa only [eq_comm] using coefficient_average_same_scale S c b hs.symm (Ad T Z)
      by_cases h : c = b
      · simpa [h, hT h, Ad] using e
      · simpa [h] using e
    rw [← hf, map_sub, Pi.sub_apply]
    abel
  rw [hcal]
  refine (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans ?_)
  exact le_of_eq (by ring)

open RelativeAverage in
open scoped Matrix.Norms.L2Operator in
/-- In a gauge with controlled logarithms along the bump paths, the change
in the same-scale entry is bounded by the averaging and path perturbations. -/
theorem sameScaleEntry_bound_of_local_active {G : GaugeGroup N}
    (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (b c : LBond S) (hb : 0 < b.scale) (hs : c.scale = b.scale)
    {C3 ε : ℝ} (hC3 : 0 ≤ C3) (hε : 0 ≤ ε) (hle : ε ≤ 1 / 32)
    (hQ : ∀ A : Form1 N (SequenceAverages.N0 S),
      ‖Qat S U A (rowIndex S b) - Qat S oneC A (rowIndex S b)‖ ≤
        C3 * ε * (((S.L : ℝ) ^ b.scale) ^ 4)⁻¹ *
          ∑ e ∈ Bq S b.scale (initialFine S b) b.1.2.2, ‖A e.2 e.1‖)
    (hpath : ∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
      coefficient S c e.2 e.1 ≠ 0 → ∀ d ∈ transportPath S c e.1,
        ∃ X : Mat, U.val d = expU (Complex.I • X) ∧ ‖X‖ ≤ ε * ((S.L : ℝ) ^ c.scale)⁻¹)
    (Z : Mat) : ‖sameScaleEntry S U b c Z‖ ≤ (C3 + 192) * ε * 1280 * ‖Z‖ := by
  have h := sameScaleEntry_bound_of_reference S hn U hU b c hs hC3 hε
    (K := 36) (by norm_num) hQ 1 (fun _ => rfl) Z (by
      intro e he hz
      simpa [Ad] using transportPath_Ad_sub_le S U hU hε hle c (hs ▸ hb) hz (hpath e he hz) Z)
  exact h.trans (by gcongr <;> norm_num)

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
/-- Version with a bound on the whole sequence of levels. -/
theorem sameScaleEntry_bound_of_local {G : GaugeGroup N}
    (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (b c : LBond S) (hb : 0 < b.scale) (hs : c.scale = b.scale)
    {C3 ε : ℝ} (hC3 : 0 ≤ C3) (hε : 0 ≤ ε) (hle : ε ≤ 1 / 32)
    (hQ : ∀ A : Form1 N (SequenceAverages.N0 S),
      ‖Qat S U A (rowIndex S b) - Qat S oneC A (rowIndex S b)‖ ≤
        C3 * ε * (((S.L : ℝ) ^ b.scale) ^ 4)⁻¹ *
          ∑ e ∈ Bq S b.scale (initialFine S b) b.1.2.2, ‖A e.2 e.1‖)
    (hpath : ∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
      coefficient S c e.2 e.1 ≠ 0 → ∀ d ∈ transportPath S c e.1,
        ∃ X : Mat, U.val d = expU (Complex.I • X) ∧ ‖X‖ ≤ ε * ((S.L : ℝ) ^ c.scale)⁻¹)
    (Z : Mat) : ‖sameScaleEntry S U b c Z‖ ≤ (C3 + 192) * ε * 1280 * ‖Z‖ := by
  exact sameScaleEntry_bound_of_local_active S (fun l _ => hn l) U hU b c hb hs hC3 hε hle hQ hpath Z

open scoped Matrix.Norms.L2Operator in
/-- The same-scale estimate in the original gauge from a local gauge with
small logarithms on the averaging box and on the relevant bump paths. -/
theorem sameScaleEntry_bound_of_gauge_logs_uniform_active (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hN : 1 ≤ N) (L : ℕ) (hL₀ : 3 ≤ L) : ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, l < S.k → 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ (b c : LBond S), 0 < b.scale → c.scale = b.scale →
      ∀ (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.carrier) → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ δ →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ ε * ((S.L : ℝ) ^ b.scale)⁻¹) →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        coefficient S c e.2 e.1 ≠ 0 → ∀ d ∈ transportPath S c e.1,
          ∃ X : Mat, (U.gauge u).val d = expU (Complex.I • X) ∧
            ‖X‖ ≤ ε * ((S.L : ℝ) ^ c.scale)⁻¹) →
      ∀ Z : Mat, ‖sameScaleEntry S U b c Z‖ ≤ (C3 + 192) * ε * 1280 * ‖Z‖ := by
  letI : NeZero N := ⟨by omega⟩
  obtain ⟨δ, C3, hδ, hC3, hdiff⟩ := Qat_diff_le_of_box_logs_uniform_active G hGc hN L hL₀
  obtain ⟨δg, hδg, hcov⟩ := Qseq_gauge_of_box_logs_uniform_active G hGc hN L hL₀
  refine ⟨min (min δ δg) (1 / 32), C3, lt_min (lt_min hδ hδg) (by norm_num), hC3, ?_⟩
  intro S hSL hn U hU b c hb hs u hu ε hε hεδ hbox hpath Z
  have hV : LatticeKappa.IsGField G (U.gauge u) := fun i x =>
    G.carrier.mul_mem (G.carrier.mul_mem (hu x) (hU i x))
      (G.carrier.inv_mem (hu (x + unit _ i)))
  have hunit (x : Site (SequenceAverages.N0 S)) (W : Mat) : ‖Ad (u x) W‖ = ‖W‖ :=
    SupportCont.opNorm_Ad_unitary (G.unitary _ (hu x)) W
  have hεd : ε ≤ min δ δg := hεδ.trans (min_le_left _ _)
  have hQ := hdiff S hSL hn (rowIndex_mem S b) (U.gauge u) hε
    (hεd.trans (min_le_left _ _)) hbox
  have h := sameScaleEntry_bound_of_local_active S hn (U.gauge u) hV b c hb hs hC3 hε
    (hεδ.trans (min_le_right _ _)) hQ hpath (Ad (u (initialFine S c)) Z)
  have hQcov := hcov S hSL hn U b u hu hε (hεd.trans (min_le_right _ _)) hbox
  simpa only [sameScaleEntry_gauge_of_average S U u b c hQcov, hunit] using h

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
/-- Version with a bound on the whole sequence of levels. -/
theorem sameScaleEntry_bound_of_gauge_logs_uniform (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hN : 1 ≤ N) (L : ℕ) (hL₀ : 3 ≤ L) : ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
    ∀ (S : SeqDom), S.L = L → ∀ (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ (b c : LBond S), 0 < b.scale → c.scale = b.scale →
      ∀ (u : Site (SequenceAverages.N0 S) → GLN), (∀ x, u x ∈ G.carrier) → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ δ →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ ε * ((S.L : ℝ) ^ b.scale)⁻¹) →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        coefficient S c e.2 e.1 ≠ 0 → ∀ d ∈ transportPath S c e.1,
          ∃ X : Mat, (U.gauge u).val d = expU (Complex.I • X) ∧
            ‖X‖ ≤ ε * ((S.L : ℝ) ^ c.scale)⁻¹) →
      ∀ Z : Mat, ‖sameScaleEntry S U b c Z‖ ≤ (C3 + 192) * ε * 1280 * ‖Z‖ := by
  obtain ⟨δ, C3, hδ, hC3, hbound⟩ := sameScaleEntry_bound_of_gauge_logs_uniform_active G hGc hN L hL₀
  refine ⟨δ, C3, hδ, hC3, ?_⟩
  intro S hSL hn
  exact hbound S hSL (fun l _ => hn l)

open SFBox RelativeAverage in
open scoped Matrix.Norms.L2Operator in
theorem sameScaleEntry_bound_of_gauge_logs (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hN : 1 ≤ N) : ∃ δ C3 : ℝ, 0 < δ ∧ 0 ≤ C3 ∧
    ∀ (hn : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l)
      (U : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U →
      ∀ (b c : LBond S), 0 < b.scale → c.scale = b.scale →
      ∀ (u : Fine → GLN), (∀ x, u x ∈ G.carrier) → ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ δ →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        ∃ X : Mat, (U.gauge u) e.2 e.1 = expU (Complex.I • X) ∧
          ‖X‖ ≤ ε * ((S.L : ℝ) ^ b.scale)⁻¹) →
      (∀ e ∈ Bq S b.scale (initialFine S b) b.1.2.2,
        coefficient S c e.2 e.1 ≠ 0 → ∀ d ∈ transportPath S c e.1,
          ∃ X : Mat, (U.gauge u).val d = expU (Complex.I • X) ∧
            ‖X‖ ≤ ε * ((S.L : ℝ) ^ c.scale)⁻¹) →
      ∀ Z : Mat, ‖sameScaleEntry S U b c Z‖ ≤ (C3 + 192) * ε * 1280 * ‖Z‖ := by
  obtain ⟨δ, C3, hδ, hC3, h⟩ := sameScaleEntry_bound_of_gauge_logs_uniform G hGc hN S.L S.three_le_L
  exact ⟨δ, C3, hδ, hC3, h S rfl⟩

end LayerBump
end BlockFormDirichlet
end CoreLean
