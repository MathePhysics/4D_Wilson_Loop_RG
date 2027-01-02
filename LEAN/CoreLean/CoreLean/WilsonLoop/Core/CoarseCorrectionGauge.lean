module

public import CoreLean.WilsonLoop.Core.MovedImageCurvature
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalAverages
import CoreLean.WilsonLoop.Core.DivergenceFormsCongr
import CoreLean.WilsonLoop.Core.MovedAverageCurvature

/-!
# The coarse field and transport correction in a patch gauge

Supplement `lem:moved-image`, “The patches and their gauge” and “The local products”.

* `IsNearTrivialOn.firstMovedField_gauge` gives covariance of `eq:moved-average-field`
  with a uniform smallness bound at both ends of a coarse bond.
* `transportCorrection_congr_of_dinf_le` localises the product of `eq:local-form-product`.
* `exists_coarse_correction_gauge` bounds the transformed links on the one-step
  neighbourhood and identifies the transformed correction on the patch.

We apply covariance to the inverse gauge of the extended data. This only requires
chart bounds on the extension, and agreement on the fine bonds read by the two blocks.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  PairConcrete LatticePaths WilsonLoop Blocks LatticeKappa RegularAverages RelativeAverage
  RetainedUnit BlockHolonomies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop

variable {n h : ℕ} [NeZero n]

/-- Both fields satisfy the chart condition of Core `prop:relative-average` on each
block inside the region of the near-triviality estimates, Supplement `lem:moved-image`. -/
private theorem IsNearTrivialOn.goodAt_expMul
    {V : Config N n} {ξ : Form1 N n} {a t r : ℝ} {R : Set (Site n)}
    (H : IsNearTrivialOn V ξ a t r R) (hV : IsGField G V) (hξ : ∀ μ z, ξ μ z ∈ G.lie)
    (ha : 0 < a) (hat : a ≤ t) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hc : 20480 * Real.sqrt N * (2 * h + 1) ^ 2 * r ≤ 1)
    {z : Site n} (hz : RegB z h ⊆ R) :
    GoodAt V z h ∧ GoodAt (expMul (a : ℂ) ξ V) z h := by
  have ht := ha.trans_le hat
  have hq : (a / t) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one ht).2 hat)
  have hsmall : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * (5 * r * (a / t) ^ 2) ≤ 1 := by
    calc
      _ = 20480 * Real.sqrt N * (2 * h + 1) ^ 2 * r * (a / t) ^ 2 := by ring
      _ ≤ 1 := (mul_le_of_le_one_right (by positivity) hq).trans hc
  have hP : PlaqBoundHS V R (r * (a / t) ^ 2) := fun i j x hx ↦ H.plaq_le i j x hx.1
  have hP' := plaqBoundHS_expMul hV hξ ha ht hr₁ H.plaq_le H.field_le
  refine ⟨goodAt_of_plaqBoundHS hV.gauge (hP.mono hz ?_) hsmall,
    goodAt_of_plaqBoundHS (hV.expMul a hξ).gauge (hP'.mono hz le_rfl) hsmall⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Covariance of Supplement `eq:moved-average-field` at one coarse bond, with
chart bounds from the fine data within `3h + 1` of the lifted start (`lem:moved-image`). -/
theorem IsNearTrivialOn.firstMovedField_gauge {m k : ℕ}
    {V : Config N (nn h m (k + 1) 0)} {ξ : Form1 N (nn h m (k + 1) 0)}
    {a t r : ℝ} {y : Site (nn h m (k + 1) 1)}
    (H : IsNearTrivialOn V ξ a t r {z | dinf z (up h m (k + 1) 0 y) ≤ 3 * h + 1})
    (hV : IsGField G V) (hξ : ∀ μ z, ξ μ z ∈ G.lie)
    (ha : 0 < a) (hat : a ≤ t) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hc : 20480 * Real.sqrt N * (2 * h + 1) ^ 2 * r ≤ 1)
    {u : Site (nn h m (k + 1) 0) → GLN} (hu : ∀ x, u x ∈ G.carrier) (μ : Fin 4) :
    firstMovedField (V.gauge u) a (AdF1 u ξ) μ (y.cast (nn_succ_succ h m k 0)) =
      Ad (u (up h m (k + 1) 0 y)) (firstMovedField V a ξ μ (y.cast (nn_succ_succ h m k 0))) := by
  let z := up h m (k + 1) 0 y
  have hbox : boxR z (loD h) (hiD h μ μ) ⊆ {w | dinf w z ≤ 3 * h + 1} := by
    intro w hw
    refine dinf_le_of_mem_boxR_of_bounds hw fun σ ↦ ?_
    simp only [loD, hiD]
    split_ifs <;> omega
  obtain ⟨hv, hw⟩ := H.goodAt_expMul hV hξ ha hat hr hr₁ hc
    ((regB_subset_boxR z μ).trans hbox)
  obtain ⟨hv', hw'⟩ := H.goodAt_expMul hV hξ ha hat hr hr₁ hc
    ((regB_cPlus_subset_boxR z μ).trans hbox)
  rw [SignedPerm.expMul_eq_moveC] at hw hw'
  have hnorm (w) (X : Mat) : ‖Ad (u w) X‖ ≤ 2 * ‖X‖ := by
    rw [SmallPlaquettes.norm_Ad_unitary G (hu w)]
    exact le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  have e : (a : ℂ) • AdF1 u ξ = AdF u ((a : ℂ) • ξ) := by
    funext ν w
    simp only [AdF1, AdF, Pi.smul_apply, Ad_smul]
  rw [firstMovedField_apply, firstMovedField_apply, e, Ad_smul]
  exact congrArg _ (relLog_of_relAvg (u z) (relAvg_gauge V u _ z μ h
    (hnorm z) (hnorm _) hv.expsG_le hw.expsG_le hv'.expsG_le hw'.expsG_le))

/-- The correction of Supplement `lem:moved-image` at a site only reads bonds starting
within two steps of it, by the backward shifts of `eq:local-form-product`. -/
theorem transportCorrection_congr_of_dinf_le (a : ℂ) (hG : G.LieInput)
    {U V : Config N n} {Z ξ : Form1 N n} {x : Site n}
    (H : ∀ μ z, dinf z x ≤ 2 → U μ z = V μ z ∧ Z μ z = ξ μ z) (μ : Fin 4) :
    transportCorrection a hG U Z μ x = transportCorrection a hG V ξ μ x := by
  have hW (κ z) (hz : dinf z x ≤ 2) :
      expMul a Z U κ z = expMul a ξ V κ z := by
    rw [expMul, expMul, (H κ z hz).1, (H κ z hz).2]
  rw [transportCorrection_eq_localFormProduct, transportCorrection_eq_localFormProduct,
    localFormProduct, localFormProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd : dinf (x - unit n i.2.1) x ≤ 1 := dinf_sub_unit x _
  have hp : PlaqIn {z | dinf z x ≤ 2} i.2.1 i.1 (x - unit n i.2.1) := by
    refine ⟨hd.trans (by decide), WalkFamilies.dinf_add_succ hd,
      WalkFamilies.dinf_add_succ hd, ?_⟩
    rw [sub_add_cancel]
    exact WalkFamilies.dinf_add_succ (WalkFamilies.dinf_self_le' x 1)
  have hc := curv_congr_in a hG (fun κ z hz ↦ hW κ z hz.1) hp
  simp only [productCoeff, TransverseIndex.ofs_shift, transportCoeff,
    hW _ _ (hd.trans (by decide)), (H _ _ (hd.trans (by decide))).1]
  exact congrArg _ hc

end WilsonLoop

namespace Lattices.SeqDom.IsLocalShift

variable {A : SeqDom} {s : A.IsLocalShift}

local notation "Fine" => SequenceAverages.N0
local notation "Coarse" => nn (hS A) A.mT (A.k + 1) 1
local notation "toA" => nn_succ_succ (hS A) A.mT A.k 0

/-- Two coarse steps and the two endpoint blocks fit inside the fine neighbourhood
of the patch in Supplement `lem:moved-image`. -/
private theorem mem_siteNbhd_blockCentres_of_near {Y : Finset (Site (Fine A))}
    {y : Site Coarse} (hy : y.cast toA ∈ siteNbhd Y 2)
    {z : Site (Fine s.fine)} (hz : dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 3 * hS A + 1) :
    z ∈ siteNbhd (s.blockCentres Y) (5 * A.L + 1) := by
  obtain ⟨x, hx, hd⟩ := mem_siteNbhd.1 hy
  obtain ⟨w, rfl⟩ := Site.cast_surjective toA x
  rw [dinf_cast] at hd
  refine mem_siteNbhd.2 ⟨_, mem_blockCentres.2 ⟨_, hx, rfl⟩, ?_⟩
  rw [fineBase_cast, L_eq A]
  refine (dinf_triangle _ (up (hS A) A.mT (A.k + 1) 0 y) _).trans ?_
  exact (add_le_add hz ((dinf_up_le (Nat.succ_pos A.k) y w).trans
    (Nat.mul_le_mul_left _ hd))).trans (by omega)

/-- The average and the field of `eq:pull-back` commute with the patch gauge where
the two fine extensions agree with the transformed data, Supplement `lem:moved-image`. -/
private theorem coarse_gauge_of_near (hG : G.LieInput)
    {U V : Config N (Fine s.fine)} {Z ξ : Form1 N (Fine s.fine)}
    {u : Site (Fine s.fine) → GLN} (hu : ∀ z, u z ∈ G.carrier)
    {D : Finset (Site (Fine s.fine))} (hU : EqOnBondsIn D (U.gauge u) V)
    (hZ : EqOnBondsIn D (AdF1 u Z) ξ) {y : Site Coarse}
    (hD : ∀ z, dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 3 * hS A + 1 → z ∈ D)
    {t r : ℝ} (H : IsNearTrivialOn V ξ (a0 s.fine) t r
      {z | dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 3 * hS A + 1})
    (hV : IsGField G V) (hξ : ∀ μ z, ξ μ z ∈ G.lie)
    (hat : a0 s.fine ≤ t) (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    (hc : 20480 * Real.sqrt N * (2 * (hS A : ℝ) + 1) ^ 2 * r ≤ 1) (μ : Fin 4) :
    s.twoRunAverage V μ (y.cast toA) =
        (s.twoRunAverage U).gauge (fun x ↦ u (s.fineBase x)) μ (y.cast toA) ∧
      (s.realPull hG V ξ).A μ (y.cast toA) =
        Ad (u (s.fineBase (y.cast toA))) ((s.realPull hG U Z).A μ (y.cast toA)) := by
  constructor
  · refine (firstAverage_congr_of_near (h := hS A) (m := A.mT)
      (y := y) hU hD μ).symm.trans ?_
    have he := SFCov.Mcfg_gauge (hS A) A.mT (A.k + 1) 0 (Nat.succ_pos _) U u
    have hM : s.twoRunAverage (U.gauge u) =
        (s.twoRunAverage U).gauge (fun x ↦ u (s.fineBase x)) :=
      (congrArg (Config.cast toA) he).trans (Config.cast_gauge _ _ _)
    exact congrFun (congrFun hM μ) _
  -- The chart estimate is available for the extension, so use the inverse gauge.
  · have hU' : EqOnBondsIn D U (V.gauge u⁻¹) := by
      intro b hb
      rw [Config.gauge, ← hU b hb, Config.gauge, Pi.inv_apply, Pi.inv_apply]
      group
    have hZ' : EqOnBondsIn D Z (AdF1 u⁻¹ ξ) := by
      intro b hb
      rw [AdF1, ← hZ b hb, AdF1, Pi.inv_apply, Ad_inv_Ad]
    have he := firstMovedField_congr_of_near (h := hS A) (m := A.mT)
      (y := y) hU' hZ' hD (aC s.fine) μ
    have hi : ∀ z, u⁻¹ z ∈ G.carrier := fun z ↦ G.carrier.inv_mem (hu z)
    have he' := he.trans (H.firstMovedField_gauge hV hξ (a0_pos s.fine) hat hr hr₁ hc hi μ)
    refine Eq.trans ?_ (congrArg (Ad (u (s.fineBase (y.cast toA)))) he'.symm)
    rw [fineBase_cast]
    exact (Ad_Ad_inv' _ _).symm

/-- Supplement `lem:moved-image`, “The patches and their gauge”. Given the fine
extensions and their near-triviality estimates, the restricted gauge makes the coarse
links on the one-step neighbourhood small and transports the coarse correction at each
site of the patch. The smallness threshold is uniform in the patch, gauge and fields. -/
theorem exists_coarse_correction_gauge (hG : G.LieInput) (hGc : IsClosed G.mats)
    (L : ℕ) (hL : 28 ≤ L) :
    ∃ c > (0 : ℝ), ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L →
      ∀ {j : ℕ} {Y : Finset (Site (Fine A))} {U V : Config N (Fine s.fine)}
        {Z ξ : Form1 N (Fine s.fine)} {r : ℝ}, 1 ≤ j → j ≤ A.k → 0 ≤ r → r ≤ c →
      IsGField G V → (∀ μ z, ξ μ z ∈ G.lie) →
      ∀ u : Site (Fine s.fine) → G.carrier,
      EqOnBondsIn (siteNbhd (s.blockCentres Y) (5 * A.L + 3)) (U.gauge (fun x ↦ u x)) V →
      EqOnBondsIn (siteNbhd (s.blockCentres Y) (5 * A.L + 3)) (AdF1 (fun x ↦ u x) Z) ξ →
      IsNearTrivialOn V ξ (a0 s.fine) (sp A.L A.k j) r
        (siteNbhd (s.blockCentres Y) (5 * A.L + 1)) →
      (∀ b ∈ bondsIn (siteNbhd Y 1),
        ‖((s.twoRunAverage U).gauge (fun x ↦ u (s.fineBase x)) b.1 b.2 : Mat) - 1‖ ≤
          a0 A / sp A.L A.k j) ∧
      ∀ x ∈ Y, ∀ μ,
        transportCorrection (aC A) hG (s.twoRunAverage V) (s.realPull hG V ξ).A μ x =
          Ad (u (s.fineBase x))
            (transportCorrection (aC A) hG (s.twoRunAverage U) (s.realPull hG U Z).A μ x) := by
  obtain ⟨c, C, hc, hC, havg⟩ :=
    exists_isAverageNearTrivialAt hG hGc ((L - 1) / 2) (by omega)
  refine ⟨min (min c 1) (min (1 / (1 + C)) (1 / (1 + 20480 * Real.sqrt N * (L : ℝ) ^ 2))),
    by positivity, ?_⟩
  rintro A s rfl j Y U V Z ξ r hj hk hr hrc hV hξ u hU hZ H
  rw [← show hS A = (A.L - 1) / 2 from rfl] at havg
  rw [le_min_iff, le_min_iff, le_min_iff] at hrc
  obtain ⟨⟨hrc, hr₁⟩, hlink, hchart⟩ := hrc
  have hmul (K : ℝ) (hK : 0 ≤ K) (hle : r ≤ 1 / (1 + K)) : K * r ≤ 1 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hr).trans
      ((le_div_iff₀' (by positivity)).1 hle)
  have hsmall : 20480 * Real.sqrt N * (2 * (hS A : ℝ) + 1) ^ 2 * r ≤ 1 := by
    have hL' : (A.L : ℝ) = 2 * (hS A : ℝ) + 1 := by exact_mod_cast L_eq A
    rw [← hL']
    exact hmul _ (by positivity) hchart
  have hm : ((2 * hS A + 1 : ℕ) : ℝ) * a0 s.fine = a0 A := by
    rw [← L_eq A, L_mul_a0_fine]
  have ha := a0_pos s.fine
  have hat : a0 s.fine ≤ sp A.L A.k j :=
    (le_mul_of_one_le_left ha.le (by exact_mod_cast Nat.le_add_left 1 (2 * hS A))).trans
      (hm.trans_le (a0_le_sp j))
  let e := nn_succ_succ (hS A) A.mT A.k 0
  -- The same fine neighbourhood covers the two blocks at every start in the stencil.
  have hnear (y : Site (nn (hS A) A.mT (A.k + 1) 1)) (hy : y.cast e ∈ siteNbhd Y 2) :
      IsNearTrivialOn V ξ (a0 s.fine) (sp A.L A.k j) r
        {z | dinf z (up (hS A) A.mT (A.k + 1) 0 y) ≤ 3 * hS A + 1} :=
    H.mono fun _ hz ↦ mem_siteNbhd_blockCentres_of_near hy hz
  let w := fun x ↦ (u (s.fineBase x) : GLN)
  have heq (μ) (x) (hx : x ∈ siteNbhd Y 2) :
      s.twoRunAverage V μ x = (s.twoRunAverage U).gauge w μ x ∧
      (s.realPull hG V ξ).A μ x = AdF1 w (s.realPull hG U Z).A μ x := by
    obtain ⟨y, rfl⟩ := Site.cast_surjective e x
    refine coarse_gauge_of_near hG (fun z ↦ (u z).2) hU hZ (y := y) ?_ (hnear y hx)
      hV hξ hat hr hr₁ hsmall μ
    exact fun _ hz ↦ siteNbhd_mono (Finset.Subset.refl _) (by omega)
      (mem_siteNbhd_blockCentres_of_near hx hz)
  constructor
  · rintro ⟨μ, x⟩ hb
    have hx : x ∈ siteNbhd Y 2 :=
      siteNbhd_mono (Finset.Subset.refl _) (by decide : 1 ≤ 2) (mem_bondsIn.1 hb).1
    obtain ⟨y, rfl⟩ := Site.cast_surjective e x
    obtain ⟨ν, hν⟩ := exists_ne μ
    have h := havg (m := A.mT) (k := A.k) (by omega) V hV ξ hξ ha
      (hm.trans_le (a0_le_sp j)) hr hrc y hν.symm (hnear y hx)
    have hle := h.link_le
    rw [hm] at hle
    change ‖((s.twoRunAverage U).gauge w μ (y.cast e) : Mat) - 1‖ ≤ _
    rw [← (heq μ _ hx).1]
    exact hle.trans (mul_le_of_le_one_left (div_nonneg (a0_pos A).le (ha.trans_le hat).le)
      (hmul C hC hlink))
  · intro x hx μ
    refine (transportCorrection_congr_of_dinf_le (aC A) hG
      (fun κ z hz ↦ heq κ z (mem_siteNbhd.2 ⟨x, hx, hz⟩)) μ).trans ?_
    rw [transportCorrection_gauge _ _ _ _ (u := w) (fun z ↦ (u (s.fineBase z)).2)]
    rfl

end Lattices.SeqDom.IsLocalShift

end CoreLean
