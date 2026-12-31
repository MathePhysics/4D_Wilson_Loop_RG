module

public import CoreLean.LocalUnitsFinal
public import CoreLean.RetainedDivergenceFixedPoints
public import CoreLean.RetainedDivergenceOperatorChart
public import CoreLean.RetainedUnitLatticeLandau
public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.FluctuationResponse
public import CoreLean.WilsonLoop.Core.FullSeqLayers
public import CoreLean.ZoneCone

/-!
# The bounds of the fluctuation covariance at the trivial configuration

Upstream's `retained_divergence_operators` (Core `prop:divergence-operators`) bounds the
fluctuation covariance `𝔊` at a pair of Core `def:pair-setting` in every weight of a small rate.
This file reads it at the trivial pair, where all the sizes of the setting vanish, and for a source
`f` without a divergence part, and gives the pointwise bounds on a full sequence.

## Main definitions

* `CoreLean.WalkLocal.SiteWeightOfRate` bounds the growth of a positive weight on sites
  in units of a given length.

## Main statements

* `CoreLean.WalkLocal.SiteWeightOfRate.landauWeightOfRate` restricts the site weight to
  determining blocks on a full sequence.
* `CoreLean.WalkLocal.landauLocalHolder_sample_le`: a difference quotient is at most the local
  Hölder norm.
* `CoreLean.WilsonLoop.retainedPairBackgroundSetting_oneC_of_nonneg`: the trivial pair is in the
  setting, for all nonnegative constants.
* `CoreLean.WilsonLoop.exists_fluctuationCovariance_oneC_le`: the bound of the norms of `𝔊f`.
* `CoreLean.WilsonLoop.exists_fluctuationCovariance_oneC_le_of_isFull`: the values, the gradient
  and the Hölder quotients of the gradient of `𝔊f` on a full sequence.

## References

* Core `prop:divergence-operators` (iv), `eq:divergence-fluctuation`, `def:pair-setting`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete Blocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N]

namespace WalkLocal

/-- The site version of `landauWeightOfRate` for Core `prop:divergence-operators` (iv).
A distance of `ℓ` lattice steps allows the weight to grow by a factor of `exp r`. -/
structure SiteWeightOfRate {n : ℕ} (ℓ r : ℝ) (ω : Site n → ℝ) : Prop where
  /-- The weight is strictly positive everywhere. -/
  pos : ∀ x, 0 < ω x
  /-- Growth in the supremum metric, measured in units of `ℓ`. -/
  le_exp_mul : ∀ x x', ω x ≤ Real.exp (r * (dinf x x' / ℓ)) * ω x'

/-- The unit weight is admissible at any nonnegative rate and length
(Core `prop:divergence-operators` (iv)). -/
theorem SiteWeightOfRate.one {n : ℕ} {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r) :
    SiteWeightOfRate ℓ r (1 : Site n → ℝ) := by
  refine ⟨fun _ ↦ one_pos, fun x x' ↦ ?_⟩
  rw [Pi.one_apply, Pi.one_apply, mul_one]
  exact Real.one_le_exp (by positivity)

/-- The exponential of minus the distance to the cell centre is an admissible
weight for Core `prop:divergence-operators` (iv). -/
theorem siteWeightOfRate_exp_dinf {n : ℕ} [NeZero n] (c : Site n) {ℓ r : ℝ}
    (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r) :
    SiteWeightOfRate ℓ r (fun x ↦ Real.exp (-(r * (dinf x c / ℓ)))) := by
  refine ⟨fun _ ↦ Real.exp_pos _, fun x x' ↦ ?_⟩
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h : (dinf x' c : ℝ) ≤ dinf x x' + dinf x c := by
    rw [dinf_comm x x']; exact_mod_cast dinf_triangle x' x c
  have hd := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hℓ) hr
  rw [add_div] at hd
  linarith

/-- On a full sequence the block distance dominates site distance in units of `L^p`,
so restricting the weight to the block centres preserves its rate
(Core `eq:divergence-fluctuation`). -/
theorem SiteWeightOfRate.landauWeightOfRate {S : SeqDom} {p : ℕ} {r : ℝ}
    {ω : Site (SequenceAverages.N0 S) → ℝ} (hω : SiteWeightOfRate ((S.L : ℝ) ^ p) r ω)
    (hp : S.IsFull p) (hr : 0 ≤ r) :
    WalkLocal.landauWeightOfRate (S := S) r (fun y ↦ ω y.1) := by
  refine ⟨fun y ↦ hω.pos y.1, fun y z ↦ (hω.le_exp_mul y.1 z.1).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 <| mul_le_mul_of_nonneg_left
    (S.dF_ge_dinf (hp.Ω_eq_empty_of_lt (Nat.lt_succ_self p)) y.1 z.1) hr) (hω.pos _).le

variable {S : SeqDom} {ι : Type*}

omit [NeZero N] in
/-- The local Hölder norm is nonnegative. -/
theorem landauLocalHolderNorm_nonneg (V : Config N (SequenceAverages.N0 S)) {w : Bp S → ℝ}
    (hw : ∀ y, 0 ≤ w y) (β σ : ℝ)
    (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ landauLocalHolderNorm V w β σ f := by
  refine Real.iSup_nonneg fun y ↦ mul_nonneg (mul_nonneg (hw y)
    (Real.rpow_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) _)) (add_nonneg ?_ ?_)
  · refine Real.sSup_nonneg ?_
    rintro t ⟨i, x, -, rfl⟩
    exact norm_nonneg _
  · refine Real.sSup_nonneg ?_
    rintro t ⟨i, x, x', path, -, -, -, -, -, rfl⟩
    positivity

omit [NeZero N] in
/-- **A term of the local Hölder norm is at most the norm**: the weighted difference quotient of two
sites of one local cube. -/
theorem landauLocalHolder_sample_le [Finite ι] (V : Config N (SequenceAverages.N0 S))
    {w : Bp S → ℝ} (hw : ∀ y, 0 ≤ w y) (β σ : ℝ)
    (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) (i : ι) (y : Bp S)
    {x x' : Site (SequenceAverages.N0 S)} {path : List (Bond (SequenceAverages.N0 S))}
    (hx : dinf y.1 x < S.L ^ S.toDomSeq.sc y.1) (hx' : dinf y.1 x' < S.L ^ S.toDomSeq.sc y.1)
    (hne : x ≠ x') (hd : d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1)
    (hp : Transports.IsShortest x x' path) :
    w y * (a0 S * aB S y) ^ (-σ) * (((d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) *
      ‖Ad (V.hol path) (f i x') - f i x‖) ≤ landauLocalHolderNorm V w β σ f := by
  have ha : 0 ≤ w y * (a0 S * aB S y) ^ (-σ) := mul_nonneg (hw y)
    (Real.rpow_nonneg (mul_nonneg (a0_pos S).le (aB_pos S y).le) _)
  have h := le_ciSup (Set.finite_range fun y : Bp S ↦ w y * (a0 S * aB S y) ^ (-σ) *
    (sSup {t | ∃ i x, dinf y.1 x < S.L ^ S.toDomSeq.sc y.1 ∧ t = ‖f i x‖} +
      sSup {t | ∃ i x x' path, dinf y.1 x < S.L ^ S.toDomSeq.sc y.1 ∧
        dinf y.1 x' < S.L ^ S.toDomSeq.sc y.1 ∧ x ≠ x' ∧ d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 ∧
        Transports.IsShortest x x' path ∧
        t = ((d1 x x' : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc y.1) ^ (-β) *
          ‖Ad (V.hol path) (f i x') - f i x‖})).bddAbove y
  refine le_trans (mul_le_mul_of_nonneg_left ?_ ha) h
  refine le_add_of_nonneg_of_le (Real.sSup_nonneg ?_) (le_csSup ?_ ?_)
  · rintro t ⟨i, x, -, rfl⟩
    exact norm_nonneg _
  · refine (Transports.holderTerms_finite (L := S.L) (j := S.toDomSeq.sc y.1) (U := V) (β := β)
      (f := f)).bddAbove.mono ?_
    rintro t ⟨i, x, x', path, -, -, hne, hd, hp, rfl⟩
    exact ⟨i, x, x', path, hne, hd, hp, rfl⟩
  · exact ⟨i, x, x', path, hx, hx', hne, hd, hp, rfl⟩

end WalkLocal

namespace WilsonLoop

open WalkLocal SFBounds RelativeAverage SmallFieldBlocks

variable {G : GaugeGroup N}

/-- **The trivial pair is a pair of Core `def:pair-setting`** with all the sizes `0`, on a sequence
with large blocks and a large separation. -/
theorem retainedPairBackgroundSetting_oneC_of_nonneg {S : SeqDom}
    (P : RetainedPropagatorCorollaryParameters S.L) {cPair cAvg c₆ cS θ ϱ : ℝ} (hG : G.LieInput)
    (h₁ : 0 ≤ cPair)
    (h₂ : 0 < cAvg) (h₃ : 0 ≤ c₆) (h₄ : 0 ≤ cS) (hm : P.size.m_sf ≤ S.mM) (hR : P.size.R_sf ≤ S.R)
    (hϱ : max ϱ (max (4 * (S.L : ℝ) ^ 2) (S.toContSeq.r1 (1 / 2) (θ / 2))) ≤
      ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hT : 16 ≤ ellT S.L S.mT) :
    RetainedPairBackgroundSetting (S := S) G Set.univ oneC 0 P cPair cAvg c₆ cS θ ϱ 0 0 0 := by
  have hV := RetainedUnit.moveC_truncD_zero S Set.univ (oneC : Config N (SequenceAverages.N0 S))
  refine ⟨⟨Or.inl rfl, hR, hϱ, hT, Or.inr ⟨hm, 1, fun _ ↦ one_mem _, ?_⟩⟩, fun _ _ ↦ one_mem _,
    RetainedSmallField.regWide_oneC _ _ _, le_rfl, ?_, fun j _ μ ν x _ ↦ ?_, le_rfl,
    fun _ _ _ ↦ (G.lieCSubmodule hG).zero_mem,
    regCovFieldOn_zero _ _, le_rfl, h₁, h₁, by simpa using h₂.le,
    by simpa using h₂.le, ?_, ?_⟩
  · funext μ x
    simp [Config.gauge, oneC]
  · rw [mul_zero]
    exact div_nonneg (retained_propagator_corollary_cutoff_bounds (N := N)
      (Nat.one_le_of_lt S.Lpos) P h₂).1.le two_pos.le
  · simp [LevelsBridge.plaq_oneC, SupportCont.hs_zero]
  · rw [mul_zero, mul_zero, add_zero]
    positivity
  · rw [hV]
    refine fun y _ x _ ↦ ⟨1, 0, fun _ _ ↦ one_mem _,
      fun μ z _ _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, ?_, ?_⟩, ?_⟩
    · simp [oneC]
    · simpa
    · intros
      simpa

omit [NeZero N] in
/-- The data `(K, ψ, p) = 0` of the trivial pair. -/
theorem retainedPairDivergenceWitness_oneC (hG : G.LieInput) (S : SeqDom)
    (β : ℝ) :
    RetainedPairDivergenceWitness (S := S) G oneC (landauDivergenceCurrent (S := S) oneC 0 0 0)
      β 0 0 0 0 := by
  have h := (G.lieCSubmodule hG).zero_mem
  refine ⟨fun _ _ _ ↦ h, by simp, fun _ ↦ h, fun _ _ ↦ h,
    rfl, fun y ↦ ⟨0, 0, le_rfl, le_rfl, by simp, by simp, by simp [Ad]⟩,
    fun y ↦ ⟨0, 0, le_rfl, le_rfl, by simp, by simp, by simp [Ad]⟩, by simp⟩

/-- **The bounds of `prop:divergence-operators` (iv) for the fluctuation covariance at `1`** (Core
`eq:divergence-fluctuation`), with constants depending on `L`, `G` and `β` only: for every weight of
a rate at most `r`, the field `𝔊p` of a source `p` and the local Hölder norm of its gradient are at
most `B` times the norm of `p`. -/
theorem exists_fluctuationCovariance_oneC_le [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ B > 0, ∃ r > 0, ∃ m₀ R₀ : ℕ, ∀ S : SeqDom, S.L = L → m₀ ≤ S.mM → R₀ ≤ S.R →
      16 ≤ ellT S.L S.mT → ∀ w : Bp S → ℝ, landauWeightOfRate r w →
      ∀ p : Form1 N (SequenceAverages.N0 S),
      landauFieldNorm oneC w (retainedFluctuationCovariance hG Set.univ oneC 0 p) +
        retainedDivergenceOperatorGradientNorm oneC w β
          (retainedFluctuationCovariance hG Set.univ oneC 0 p) ≤ B * landauValueNorm w (-3) p := by
  by_cases hL : ∃ T : SeqDom, T.L = L
  swap
  · exact ⟨1, one_pos, 1, one_pos, 0, 0, fun S hS ↦ absurd ⟨S, hS⟩ hL⟩
  obtain ⟨T, hT⟩ := hL
  have h := hT ▸ retained_divergence_operators G G.isClosed_mats hG G.isConnected_carrier T
    (cAvg := 1) (c₆ := 1) one_pos le_rfl
  obtain ⟨P, cPair, θ, ϱ, CQ, κ, γb, CT, hcP, hθ, -, -, -, -, -, -, h⟩ := h
  obtain ⟨cDiv, Bd, hcD, -, hBd, h⟩ := h β hβ hβ₁
  obtain ⟨R₁, hR₁⟩ := exists_nat_ge
    (max ϱ (max (4 * (L : ℝ) ^ 2) (T.toContSeq.r1 (1 / 2) (θ / 2))))
  refine ⟨Bd, hBd, θ / 2, by positivity, P.size.m_sf, max P.size.R_sf R₁,
    fun S hS hm hR h16 w hw p ↦ ?_⟩
  rw [← WalkFamilies.r1_eq (hS.trans hT.symm)] at hR₁
  subst hS
  have hV := RetainedUnit.moveC_truncD_zero S Set.univ (oneC : Config N (SequenceAverages.N0 S))
  have h₁ := h S rfl Set.univ oneC 0 0 0 0 0 0 0 0 le_rfl hcD.le
    (retainedPairBackgroundSetting_oneC_of_nonneg P hG hcP.le one_pos zero_le_one
      WalkFamilies.schauderGaugeCutoff_pos.le hm ((le_max_left _ _).trans hR) (hR₁.trans ?_) h16)
    (Or.inr ⟨hm, 1, fun _ ↦ one_mem _, ?_⟩) ?_
  · have h₂ := h₁.2.2.2.1.1
    simp only [hV] at h₂
    have h₃ := h₂ _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)) w (θ / 2)
      (by positivity) le_rfl hw 0 0 p
    have h₄ {ι : Type} [Finite ι] : landauLocalHolderNorm (oneC : Config N (SequenceAverages.N0 S))
        w β (-2) (fun _ : ι ↦ 0) ≤ 0 :=
      retained_local_holder_norm_le _ w (fun y ↦ (hw.1 y).le) β _ _ 0 0 0 (fun _ ↦ le_rfl)
        (fun _ ↦ le_rfl) (by simp) (by simp [Ad]) (by simp)
    have h₅ (q : Form1 N (SequenceAverages.N0 S)) :
        landauDivergenceCurrent (S := S) oneC 0 0 q = q := by
      have e : D0 (aC S) (oneC : Config N (SequenceAverages.N0 S)) 0 = 0 :=
        map_zero (D0L (aC S) (oneC : Config N (SequenceAverages.N0 S)))
      rw [landauDivergenceCurrent, WalkFamilies.Ds2_zero, e, add_zero, zero_add]
    rw [h₅, h₅] at h₃
    refine h₃.trans (mul_le_mul_of_nonneg_left ?_ hBd.le)
    exact add_le_of_nonpos_left (add_nonpos (h₄ (ι := Fin 4 × Fin 4)) (h₄ (ι := Unit)))
  · exact_mod_cast ((le_max_right _ _).trans hR).trans
      (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  · funext μ x
    simp [Config.gauge, oneC]
  · rw [hV]
    exact retainedPairDivergenceWitness_oneC hG S β

section Full

variable {S : SeqDom} {p : ℕ} {β r B M a : ℝ}
    {ω : Site (SequenceAverages.N0 S) → ℝ} {x x' : Site (SequenceAverages.N0 S)}

private theorem dinf_bc_of_isFull (hp : S.IsFull p) (x : Site (SequenceAverages.N0 S)) :
    2 * dinf x (bc S.toDomSeq x) + 1 ≤ S.L ^ p := by
  have h₁ := WalkFamilies.dinf_bc_le x
  rw [hp.sc_eq] at h₁
  have h₂ := two_half_add_one S.L_odd p
  omega

/-- Over a distance of one block the weight grows by at most `exp r`. -/
private theorem weight_le_of_dinf_le (hω : SiteWeightOfRate ((S.L : ℝ) ^ p) r ω)
    (hr : 0 ≤ r) (hx : dinf x x' ≤ S.L ^ p) : ω x ≤ Real.exp r * ω x' := by
  have hq : (0 : ℝ) < (S.L : ℝ) ^ p := pow_pos (Nat.cast_pos.2 S.Lpos) p
  exact (hω.le_exp_mul x x').trans <| mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 <|
    mul_le_of_le_one_right hr <| (div_le_one hq).2 (by exact_mod_cast hx)) (hω.pos _).le

/-- Compare the weight at a site and its value at the determining block centre
(Core `eq:divergence-fluctuation`). -/
private theorem landauSiteWeight_bounds (hp : S.IsFull p)
    (hω : SiteWeightOfRate ((S.L : ℝ) ^ p) r ω) (hr : 0 ≤ r) :
    (∀ x, ω x ≤ Real.exp r * landauSiteWeight (S := S) (fun y ↦ ω y.1) x) ∧
    ∀ x, landauSiteWeight (S := S) (fun y ↦ ω y.1) x ≤ Real.exp r * ω x := by
  constructor <;> intro x
  · exact weight_le_of_dinf_le (S := S) hω hr (x' := bc S.toDomSeq x)
      (by have := dinf_bc_of_isFull hp x; omega)
  · exact weight_le_of_dinf_le (S := S) hω hr (x := bc S.toDomSeq x)
      (by have := dinf_bc_of_isFull hp x; rw [dinf_comm]; omega)

omit [NeZero N] in
/-- Nearby sites lie in a single local cube. Read the Hölder sample on a shortest path
(Core `eq:divergence-fluctuation`). -/
private theorem holder_near_le (hp : S.IsFull p) (ha : a = a0 S * (S.L : ℝ) ^ p)
    (hω : ∀ x, 0 < ω x) (hω₂ : ω x ≤ Real.exp r * ω (bc S.toDomSeq x))
    {Y : Form1 N (SequenceAverages.N0 S)}
    (hT : retainedDivergenceOperatorGradientNorm (S := S) oneC (fun y ↦ ω y.1) β Y ≤
      B * (Real.exp r * a ^ 3 * M)) (ν i : Fin 4) (hne : x ≠ x') (hd' : 2 * d1 x x' ≤ S.L ^ p) :
    ω x * ‖Dfw (aC S) oneC ν (Y i) x' - Dfw (aC S) oneC ν (Y i) x‖ ≤
      B * Real.exp (2 * r) * a * M * ((d1 x x' : ℝ) / (S.L : ℝ) ^ p) ^ β := by
  have hq : (0 : ℝ) < (S.L : ℝ) ^ p := pow_pos (Nat.cast_pos.2 S.Lpos) p
  have ha₀ : 0 < a := ha.symm ▸ mul_pos (a0_pos S) hq
  have ht : 0 < (d1 x x' : ℝ) / (S.L : ℝ) ^ p :=
    div_pos (Nat.cast_pos.2 (Transports.d1_pos hne)) hq
  set D := Dfw (aC S) oneC ν (Y i) with hD
  obtain ⟨path, hpath⟩ := Transports.exists_shortest x x'
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hb : 2 * dinf x y.1 + 1 ≤ S.L ^ p := dinf_bc_of_isFull hp x
  have hx : dinf y.1 x < S.L ^ S.toDomSeq.sc y.1 := by
    rw [hp.sc_eq y.1, dinf_comm]
    omega
  have hx' : dinf y.1 x' < S.L ^ S.toDomSeq.sc y.1 := by
    have h₂ := dinf_triangle y.1 x x'
    have h₃ := dinf_le_d1 x x'
    rw [dinf_comm y.1 x] at h₂
    rw [hp.sc_eq y.1]
    omega
  have h₂ := (landauLocalHolder_sample_le oneC (fun y ↦ (hω y.1).le) β (-2)
    (fun q : Fin 4 × Fin 4 ↦ Dfw (aC S) oneC q.1 (Y q.2)) (ν, i) y hx hx' hne
    (by rw [hp.sc_eq]; omega) hpath).trans hT
  rw [aB, hp.sc_eq, hol_oneC, Ad_one, neg_neg, Real.rpow_two, ← ha, Real.rpow_neg ht.le,
    ← hD] at h₂
  have hpow := Real.rpow_pos_of_pos ht β
  refine le_of_mul_le_mul_right ?_ (mul_pos (pow_pos ha₀ 2) (inv_pos.2 hpow))
  calc _ ≤ Real.exp r * ω y.1 * ‖D x' - D x‖ *
        (a ^ 2 * (((d1 x x' : ℝ) / (S.L : ℝ) ^ p) ^ β)⁻¹) := by
        gcongr
    _ = Real.exp r * (ω y.1 * a ^ 2 * ((((d1 x x' : ℝ) / (S.L : ℝ) ^ p) ^ β)⁻¹ *
        ‖D x' - D x‖)) := by ring
    _ ≤ Real.exp r * (B * (Real.exp r * a ^ 3 * M)) := by gcongr
    _ = B * Real.exp (2 * r) * (a ^ 3 * M) := by rw [two_mul, Real.exp_add]; ring
    _ = _ := by field_simp

/-- At larger separations the distance factor is at least one half, so the value
estimate controls the Hölder quotient (Core `eq:divergence-fluctuation`). -/
private theorem holder_far_le {E : Type*} [SeminormedAddCommGroup E]
    {D : Site (SequenceAverages.N0 S) → E} (hω : SiteWeightOfRate ((S.L : ℝ) ^ p) r ω)
    (hr : 0 < r) (hβ : 0 < β) (hβ₁ : β < 1) (hB : 0 < B) (ha₀ : 0 < a) (hM₀ : 0 ≤ M)
    (h₁ : ∀ y, ω y * ‖D y‖ ≤ B * Real.exp (2 * r) * a * M)
    (hd : d1 x x' ≤ S.L ^ p) (hd' : ¬ 2 * d1 x x' ≤ S.L ^ p) :
    ω x * ‖D x' - D x‖ ≤ 4 * B * Real.exp (3 * r) * a * M *
      ((d1 x x' : ℝ) / (S.L : ℝ) ^ p) ^ β := by
  have hq : (0 : ℝ) < (S.L : ℝ) ^ p := pow_pos (Nat.cast_pos.2 S.Lpos) p
  have h₂ : (1 / 2 : ℝ) ≤ ((d1 x x' : ℝ) / (S.L : ℝ) ^ p) ^ β := by
    have h₃ : (1 / 2 : ℝ) ≤ (d1 x x' : ℝ) / (S.L : ℝ) ^ p := by
      rw [le_div_iff₀ hq]
      have : (S.L : ℝ) ^ p < 2 * d1 x x' := by exact_mod_cast not_le.1 hd'
      linarith
    calc (1 / 2 : ℝ) = (1 / 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 2) ^ β := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hβ₁.le
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) h₃ hβ.le
  have h₄ : ω x ≤ Real.exp r * ω x' :=
    weight_le_of_dinf_le (S := S) hω hr.le ((dinf_le_d1 x x').trans hd)
  have h₅ : 1 ≤ Real.exp r := Real.one_le_exp hr.le
  have h₆ : 0 ≤ B * Real.exp (2 * r) * a * M := by positivity
  calc ω x * ‖D x' - D x‖ ≤ ω x * (‖D x'‖ + ‖D x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (hω.pos x).le
    _ = ω x * ‖D x'‖ + ω x * ‖D x‖ := mul_add _ _ _
    _ ≤ Real.exp r * ω x' * ‖D x'‖ + ω x * ‖D x‖ := by gcongr
    _ ≤ Real.exp r * (B * Real.exp (2 * r) * a * M) + B * Real.exp (2 * r) * a * M := by
        rw [mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left (h₁ x') (Real.exp_pos r).le) (h₁ x)
    _ ≤ 2 * (Real.exp r * (B * Real.exp (2 * r) * a * M)) := by nlinarith
    _ = 4 * B * Real.exp (3 * r) * a * M * (1 / 2) := by
        rw [show 3 * r = r + 2 * r by ring, Real.exp_add]
        ring
    _ ≤ _ := by gcongr

end Full

/-- **The fluctuation covariance at `1` on a full sequence** (Core `eq:divergence-fluctuation`): on
a sequence with the only layer `p`, in the units `a = a₀L^p` of the level, the field `𝔊f`, its
gradient and the Hölder quotients of its gradient are bounded in every weight which changes by a
factor at most `e^{rt}` over the distance `t` in the units of the level. -/
theorem exists_fluctuationCovariance_oneC_le_of_isFull [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) {β : ℝ} (hβ : 0 < β) (hβ₁ : β < 1) :
    ∃ C > 0, ∃ r > 0, ∃ m₀ R₀ : ℕ, ∀ S : SeqDom, S.L = L → m₀ ≤ S.mM → R₀ ≤ S.R →
      16 ≤ ellT S.L S.mT → ∀ p : ℕ, S.IsFull p →
      ∀ ω : Site (SequenceAverages.N0 S) → ℝ, SiteWeightOfRate ((L : ℝ) ^ p) r ω →
      ∀ (f : Form1 N (SequenceAverages.N0 S)) (M : ℝ), (∀ i x, ω x * ‖f i x‖ ≤ M) →
      ∀ Y, Y = retainedFluctuationCovariance hG Set.univ oneC 0 f →
      (∀ i x, ω x * ‖Y i x‖ ≤ C * (a0 S * (L : ℝ) ^ p) ^ 2 * M) ∧
      (∀ ν i x, ω x * ‖Dfw (aC S) oneC ν (Y i) x‖ ≤ C * (a0 S * (L : ℝ) ^ p) * M) ∧
      ∀ (ν i : Fin 4) (x x' : Site (SequenceAverages.N0 S)), d1 x x' ≤ L ^ p →
        ω x * ‖Dfw (aC S) oneC ν (Y i) x' - Dfw (aC S) oneC ν (Y i) x‖ ≤
          C * (a0 S * (L : ℝ) ^ p) * M * ((d1 x x' : ℝ) / (L : ℝ) ^ p) ^ β := by
  obtain ⟨B, hB, r, hr, m₀, R₀, h⟩ := exists_fluctuationCovariance_oneC_le hG L hβ hβ₁
  refine ⟨4 * B * Real.exp (3 * r), by positivity, r, hr, m₀, R₀,
    fun S hS hm hR h16 p hp ω hwω f M hM Y hY ↦ ?_⟩
  have hω := hwω.pos
  subst hS
  have hq : (0 : ℝ) < (S.L : ℝ) ^ p := pow_pos (Nat.cast_pos.2 S.Lpos) p
  set a := a0 S * (S.L : ℝ) ^ p with ha
  have ha₀ : 0 < a := mul_pos (a0_pos S) hq
  have hM₀ : 0 ≤ M := (mul_nonneg (hω 0).le (norm_nonneg _)).trans (hM 0 0)
  have hsp (x) : vectorBlockSpacing S x = a := by rw [vectorBlockSpacing, hp.sc_eq]
  let w : Bp S → ℝ := fun y ↦ ω y.1
  have hw : landauWeightOfRate r w := hwω.landauWeightOfRate hp hr.le
  obtain ⟨hω₂, hω₃⟩ := landauSiteWeight_bounds hp hwω hr.le
  have hf : landauValueNorm w (-3) f ≤ Real.exp r * a ^ 3 * M := by
    refine landauValueNorm_le _ _ f fun i x ↦ ?_
    rw [hsp, neg_neg, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    calc _ ≤ Real.exp r * ω x * a ^ 3 * ‖f i x‖ := by gcongr; exact hω₃ x
      _ = Real.exp r * a ^ 3 * (ω x * ‖f i x‖) := by ring
      _ ≤ _ := by gcongr; exact hM i x
  have hT := (h S rfl hm hR h16 w hw f).trans (mul_le_mul_of_nonneg_left hf hB.le)
  rw [← hY] at hT
  have hNg : 0 ≤ retainedDivergenceOperatorGradientNorm oneC w β Y :=
    landauLocalHolderNorm_nonneg _ (fun y ↦ (hω _).le) _ _ _
  have hNf : 0 ≤ landauFieldNorm oneC w Y := le_trans (by
    have := hsp 0; have := (hω (bc S.toDomSeq 0)).le
    exact mul_nonneg (mul_nonneg this (vectorBlockSpacing_pos S 0).le) (norm_nonneg _))
    (landauSiteWeight_mul_vectorBlockSpacing_mul_norm_le_landauFieldNorm oneC w Y 0 0)
  have h₀ (i x) : ω x * ‖Y i x‖ ≤ B * Real.exp (2 * r) * a ^ 2 * M := by
    have h₁ := (landauSiteWeight_mul_vectorBlockSpacing_mul_norm_le_landauFieldNorm oneC w Y i
      x).trans ((le_add_of_nonneg_right hNg).trans hT)
    rw [hsp] at h₁
    refine le_of_mul_le_mul_right ?_ ha₀
    calc _ ≤ Real.exp r * landauSiteWeight w x * ‖Y i x‖ * a := by gcongr; exact hω₂ x
      _ = Real.exp r * (landauSiteWeight w x * a * ‖Y i x‖) := by ring
      _ ≤ Real.exp r * (B * (Real.exp r * a ^ 3 * M)) := by gcongr
      _ = _ := by rw [two_mul, Real.exp_add]; ring
  have h₁ (ν i x) : ω x * ‖Dfw (aC S) oneC ν (Y i) x‖ ≤ B * Real.exp (2 * r) * a * M := by
    have h₁ := (landauSiteWeight_mul_vectorBlockSpacing_sq_mul_norm_Dfw_le_landauFieldNorm oneC w Y
      ν i x).trans ((le_add_of_nonneg_right hNg).trans hT)
    rw [hsp] at h₁
    refine le_of_mul_le_mul_right ?_ (pow_pos ha₀ 2)
    calc _ ≤ Real.exp r * landauSiteWeight w x * ‖Dfw (aC S) oneC ν (Y i) x‖ * a ^ 2 := by
          gcongr; exact hω₂ x
      _ = Real.exp r * (landauSiteWeight w x * a ^ 2 * ‖Dfw (aC S) oneC ν (Y i) x‖) := by ring
      _ ≤ Real.exp r * (B * (Real.exp r * a ^ 3 * M)) := by gcongr
      _ = _ := by rw [two_mul, Real.exp_add]; ring
  have he : B * Real.exp (2 * r) ≤ 4 * B * Real.exp (3 * r) := by
    have : Real.exp (2 * r) ≤ Real.exp (3 * r) := Real.exp_le_exp.2 (by linarith)
    nlinarith [Real.exp_pos (2 * r)]
  refine ⟨fun i x ↦ (h₀ i x).trans (by gcongr), fun ν i x ↦ (h₁ ν i x).trans (by gcongr),
    fun ν i x x' hd ↦ ?_⟩
  rcases eq_or_ne x x' with rfl | hne
  · simpa using mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
  by_cases hd' : 2 * d1 x x' ≤ S.L ^ p
  · exact (holder_near_le hp ha hω (hω₂ x) ((le_add_of_nonneg_left hNf).trans hT)
      ν i hne hd').trans (by gcongr)
  · exact holder_far_le (S := S) hwω hr hβ hβ₁ hB ha₀ hM₀ (h₁ ν i) hd hd'

end WilsonLoop

end CoreLean
