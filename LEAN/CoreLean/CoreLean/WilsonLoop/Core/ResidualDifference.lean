module

public import CoreLean.WilsonLoop.Core.ResidualBounds
import CoreLean.WilsonLoop.Core.GaugeFixingSources
import CoreLean.StepPartsReal
import CoreLean.UnitLatticeIIIProof
import CoreLean.WilsonLoop.Core.AverageLift
import CoreLean.WilsonLoop.Core.AverageStepCongr
import CoreLean.WilsonLoop.Core.ChangeOfBaseCoarseForms
import CoreLean.WilsonLoop.Core.ComplexAverageUnitary
import CoreLean.WilsonLoop.Core.FormDefectCurlSources
import CoreLean.WilsonLoop.Core.L1Dist
import CoreLean.WilsonLoop.Core.LocalCubeWide
import CoreLean.WilsonLoop.Core.RegularAverages

/-!
# The covariant difference of the gauge-fixing residual of the coarser run

The residual `r_A = R_A D*_Ũ(χ Q₁ A)` of run A is `Q'₁ f_B + e(A) - φ_A`, with `f_B = D*_U A` the
divergence on run B, `e(A)` the defect of the divergence and `φ_A` the scalar projection. Its
covariant difference `a₀ D_Ũ r_A` carries the shell weight `ϖ_n`: for the first term by the
oscillation of `f_B` over the blocks of the two ends of the bond, for the second by the bound of
`e(A)` at these ends, and for the third by the bound of `∇φ_A`, which gains `L^{-n}`.

## Main statements

* `MultiscaleAverages.IsCollarExtension.exists_norm_Ad_QpStep_sub_le`: the covariant difference of
  a block average along a coarse bond, by the oscillation of the function.
* `Lattices.SeqDom.IsLocalShift.exists_norm_Ad_firstQp_Ds1_sub_le`: the case of `Q'₁ f_B`.
* `Lattices.SeqDom.IsLocalShift.shellWeight_mul_localFormNorm_le`: the local norm at a block by the
  weighted norm at a neighbouring block.
* `Lattices.SeqDom.IsLocalShift.HasResidualDifference`: the bound of `a₀ D_Ũ r_A`.
* `WilsonLoop.exists_hasResidualDifference`: this bound on the local cubes, uniformly.

## Implementation notes

The form `A` is arbitrary. The source writes `Q'₁ f_B` by the face means of `A` and compares second
differences of these. Here the oscillation of `f_B` is used directly.

## References

Supplement `prop:form-defect`, `eq:projection-defect-core`, `eq:projection-defect-core-bound`,
`def:two-local-sequences`, [WL] `eq:weighted-shell-norm`, `eq:defect-sources`.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset

namespace CoreLean

open Lattices SequenceAverages SequenceOperators MultiscaleAverages SFBounds SmallFieldBlocks
  PairConcrete WalkLocal WilsonLoop LatticePaths Blocks BlockHolonomies RelativeAverage
  RegularAverages Transports SpaceStability AverageHolo ConcretePairing RetainedUnit

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)

/-! ### The difference of a block average -/

variable (N) in
/-- **The covariant difference of a block average** along a bond of the coarse lattice
(Supplement `prop:form-defect`, the bound of `a₀ D_Ũ r_A`): if `f` is at most `M` within `3h + 1`
of the centre of the first block and varies by at most `K` along the shortest paths from the
centre to these sites, the difference of `Q'(U)f` is at most `2K + C ω M`. The link of the coarse
field is unitary. -/
theorem MultiscaleAverages.IsCollarExtension.exists_norm_Ad_QpStep_sub_le (h : ℕ) [NeZero N] :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 16 * h + 5 ≤ nn h m k j →
      ∀ {U V : Config N (nn h m k j)} {W : Config N (nn h m k (j + 1))}
        {D : Set (Site (nn h m k (j + 1)))} {Y : Finset (Site (nn h m k j))} {ω : ℝ},
      IsCollarExtension U V W D Y ω → 0 ≤ ω → ω ≤ c →
      ∀ {f : Form0 N (nn h m k j)} {y : Site (nn h m k (j + 1))} (κ : Fin 4) {K M : ℝ}, y ∈ D →
      (∀ z, dinf z (up h m k j y) ≤ 3 * h + 1 → ‖f z‖ ≤ M) →
      (∀ z, dinf z (up h m k j y) ≤ 3 * h + 1 → ∀ γ, IsShortest (up h m k j y) z γ →
        ‖Ad (U.hol γ) (f z) - f (up h m k j y)‖ ≤ K) →
      ‖Ad (W κ y) (QpStep h m k j U f (y + unit _ κ)) - QpStep h m k j U f y‖ ≤
        2 * K + C * ω * M := by
  classical
  obtain ⟨c₁, C₁, hc₁, hC₁, hQ⟩ := exists_norm_Ad_QpStep_sub_le_of_subset N h
  have hL := Lr_pos h
  obtain ⟨c₂, hc₂, hsmall⟩ := exists_axialGauge_threshold N h
    (c := min c₁ (1 / (1024 * Lr h))) (by positivity)
  let T : ℝ := (8 * h + 2 : ℕ) * √N
  let R : ℝ := 2 * (4 * (3 * h + 1 : ℕ)) * T
  refine ⟨c₂, 80 * Lr h * T + 2 * (C₁ * T + R), hc₂, by positivity, ?_⟩
  intro m k j hj hn U V W D Y ω H hω hωc f y κ K M hy hM hK
  let o := up h m k j y
  let u := uG V o h
  let b : ℝ := (8 * h + 2 : ℕ) * (√N * ω)
  obtain ⟨hb, hω'⟩ := hsmall ω hω hωc
  obtain ⟨hb₁, hb₂⟩ := le_min_iff.1 hb
  have hb₀ : 0 ≤ b := by positivity
  have hV := H.isGaugeField
  have hu (z) : IsU (u z) := hol_isU hV _
  have hself (t : Site (nn h m k (j + 1))) : up h m k j t ∈ RegB (up h m k j t) h :=
    ⟨0, AxialReference.inM_zero _, (ofs_zero _).symm⟩
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM o (by simp [o]))
  -- The two blocks lie in the box of the bond, where the axial gauge is near the identity.
  have h₀ : RegB o h ⊆ boxR o (loD h) (hiD h κ κ) := regB_subset_boxR _ κ
  have h₁ : RegB (cPlus o κ h) h ⊆ boxR o (loD h) (hiD h κ κ) := regB_cPlus_subset_boxR _ κ
  have hplus : cPlus o κ h = up h m k j (y + unit _ κ) := MultiscaleAverages.cPlus_up hj y κ
  have hbox {z} (hz : z ∈ boxR o (loD h) (hiD h κ κ)) : dinf z o ≤ 3 * h + 1 :=
    dinf_le_of_mem_plaqBox_up hz
  have hP : PlaqBoundHS V (boxR o (loD h) (hiD h κ κ)) ω :=
    H.plaqBound_box hy (x := o) (by simp [o]) (by simp [o]) κ κ
  obtain ⟨X, hX, hX₁⟩ := exists_axialGauge (by omega) hV hω hP
  have hlink : ‖((u o * W κ y * (u (cPlus o κ h))⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ 40 * (Lr h * b) := by
    rw [H.average_near hy (x := o) (by simp [o]) (by simp [o]) κ,
      ← avgM_eq_of_gauge (by omega) hX h₀ h₁]
    exact (norm_avgM_sub_one_le o κ hX₁ (by
      rw [← le_div_iff₀' (by positivity)]; exact hb₂)).2
  -- In this gauge the function is close to its value at the centre of the first block.
  have hosc {z} (hz : z ∈ boxR o (loD h) (hiD h κ κ)) :
      ‖AdF0 u f z - f o‖ ≤ K + R * ω * M := by
    obtain ⟨γ, hγ⟩ := exists_shortest o z
    have hlen (σ : Fin 4) : hiD h κ κ σ - loD h σ ≤ (4 * h + 1 : ℕ) := by
      simp only [hiD, loD]
      split_ifs <;> push_cast <;> omega
    have hY {v} (hv : v ∈ boxR o (loD h) (hiD h κ κ)) : v ∈ Y :=
      H.collar y hy v ((hbox hv).trans (by omega))
    have hol : U.hol γ = V.hol γ := Config.hol_congr H.eqOn fun e he ↦
      (hγ.mem_boxR hlen (by omega) (h₀ (hself y)) hz e he).imp hY hY
    have key := norm_Ad_inv_uG_mul_uG_sub_le hn hV hω hP (h₀ (hself y)) hz hγ
      (hol ▸ hK z (hbox hz) γ hγ)
    rw [uG_base V (by omega), _root_.inv_one, one_mul] at key
    refine key.trans (add_le_add_right ?_ _)
    have hd : (d1 o z : ℝ) ≤ 4 * (3 * h + 1 : ℕ) := by
      have := hbox hz
      rw [dinf_comm] at this
      exact_mod_cast (d1_le_four_dinf o z).trans (by omega)
    calc _ ≤ 2 * (4 * (3 * h + 1 : ℕ) * ((8 * h + 2 : ℕ) * (√N * ω))) * M := by
          gcongr
          exact hM z (hbox hz)
      _ = _ := by unfold R T; ring
  have hval {t} (ht : RegB (up h m k j t) h ⊆ boxR o (loD h) (hiD h κ κ)) :
      QpStep h m k j U f t = QpStep h m k j V f t :=
    QpStep_congr_of_dinf_le (by omega) H.eqOn (fun v hv ↦ H.collar y hy v
      ((dinf_triangle v _ _).trans ((add_le_add hv (hbox (ht (hself t)))).trans (by omega)))) f
  have hmean {t} (ht : RegB (up h m k j t) h ⊆ boxR o (loD h) (hiD h κ κ)) :
      ‖Ad (u (up h m k j t)) (QpStep h m k j U f t) - f o‖ ≤
        C₁ * b * M + (K + R * ω * M) := by
    rw [hval ht]
    refine hQ (by omega) hV hu f (X := univ.filter (· ∈ boxR o (loD h) (hiD h κ κ)))
      (fun z hz ↦ by simpa using ht hz) hb₀ hb₁ (fun i hi ↦ ?_) (fun z hz ↦ ?_)
      fun z hz ↦ hosc (ht hz)
    · obtain ⟨hi₁, hi₂⟩ := mem_bondsIn.1 hi
      rw [hX i.1 i.2 (mem_filter.1 hi₁).2 (mem_filter.1 hi₂).2]
      exact hX₁ _ _
    · rw [AdF0, SupportCont.opNorm_Ad_unitary (hu z)]
      exact hM z (hbox (ht hz))
  have hsup : ‖QpStep h m k j U f (y + unit _ κ)‖ ≤ M := by
    rw [hplus] at h₁
    rw [hval h₁]
    exact norm_QpStep_le_of_isU_trans (trans_unitary (G := unitaryGauge) hV
      (goodAt_of_plaqBoundHS hV (hP.mono h₁ le_rfl) hω'))
      fun x ↦ hM _ (hbox (h₁ ⟨_, BlockPaths.offP_inM h x, rfl⟩))
  have hWu : IsU (W κ y) := by
    rw [H.average_near hy (x := o) (by simp [o]) (by simp [o]) κ]
    refine avgM_mem_unitaryGroup hV (loopsGood_of_plaqBoundHS hV
      (hP.mono (Set.union_subset h₀ h₁) le_rfl) ?_)
    linarith
  rw [hplus] at hlink h₁
  refine (norm_Ad_link_sub_le_of_gauge (V := W) (u := u ∘ up h m k j) (fun _ ↦ hu _) hWu hlink
    ((SupportCont.opNorm_Ad_unitary (hu _) _).trans_le hsup)
    ((norm_sub_le_norm_sub_add_norm_sub _ (f o) _).trans (add_le_add (hmean h₁)
      ((norm_sub_rev _ _).trans_le (hmean h₀))))).trans_eq ?_
  unfold b R T
  ring

namespace Lattices.SeqDom.IsLocalShift

variable {S : SeqDom} (s : S.IsLocalShift)

local notation "e₀" => nn_succ_succ (hS S) S.mT S.k 0

variable (N) in
/-- The term `a₀ D_Ũ Q'₁ f_B` of Supplement `prop:form-defect`, for a field small near the cut, if
the shell indices of run B are at most one above the smallness scale. It is at most the
oscillation of `f_B` and the curvature of the field. -/
theorem exists_norm_Ad_firstQp_Ds1_sub_le (h : ℕ) [NeZero N] (hh : 4 ≤ h) :
    ∃ α C : ℝ, 0 < α ∧ 0 ≤ C ∧ ∀ β ∈ Set.Ioo (0 : ℝ) 1, ∀ (S : SeqDom), hS S = h →
      ∀ (s : S.IsLocalShift), S.L ≤ S.R * S.L ^ S.mM →
      ∀ (G : GaugeGroup N) (j : ℕ) (U : Config N (SequenceAverages.N0 s.fine)),
        s.IsSmallNearCut G U j α → (∀ x, s.fine.toDomSeq.sc x ≤ j + 1) →
      ∀ K : ℝ, s.HasDivergenceBounds U β K →
      ∀ (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq),
        ∀ x ∈ s.sharedSites w, ∀ μ,
        ‖Ad (firstAverage (fun _ ↦ True) logM U μ x)
            (firstQp U (Ds1 (aC s.fine) U A) (x + unit _ μ)) -
          firstQp U (Ds1 (aC s.fine) U A) x‖ ≤
        (2 * K + C) * shellWeight S.L β (s.formShell w) * localFormNorm s.fine U β A w := by
  obtain ⟨c, C, hc, hC, hQ⟩ := IsCollarExtension.exists_norm_Ad_QpStep_sub_le N h
  refine ⟨min 1 (c / 6), 24 * C * (2 * h + 1 : ℕ), by positivity, by positivity, ?_⟩
  intro β hβ S hS' s hR G j U hU hsc K hK A w x hx μ
  subst hS'
  set α := min 1 (c / 6)
  have hα : 0 < α := by positivity
  have hα₁ : α ≤ 1 := min_le_left ..
  have hL := L_eq S
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  obtain ⟨Q, hs, hQ'⟩ := hU.small
  obtain ⟨V, Y, -, H⟩ := s.exists_isCollarExtension hU.one_le (hα₁.trans one_le_two) hs hQ'
  set ω := 6 * α / ((S.L : ℝ) ^ j) ^ 2
  have hω₀ : 0 ≤ ω := by positivity
  have hω : ω ≤ 6 / ((S.L : ℝ) ^ j) ^ 2 := by
    unfold ω
    gcongr
    linarith
  have hωc : ω ≤ c := by
    refine (div_le_self (by positivity) (one_le_pow₀ (one_le_pow₀ hL₁))).trans ?_
    have : α ≤ c / 6 := min_le_right ..
    linarith
  have hk := Nat.succ_pos S.k
  have hn : 16 * hS S + 5 ≤ nn (hS S) S.mT (S.k + 1) 0 := by
    rw [nn_succ _ _ _ 0 hk]
    have := hU.four_le 1
    nlinarith
  let e := nn_succ_succ (hS S) S.mT S.k 0
  obtain ⟨y, rfl⟩ := (Site.castEquiv e).surjective x
  rw [Site.castEquiv_apply] at hx ⊢
  obtain ⟨hy, hy'⟩ := s.mem_dir_and_up_mem_fineSites hx
  have hM := localFormNorm_nonneg s.fine U β A w
  have hA := isShellMajorant_localFormNorm s.fine U β A w
  have hf (z) (hz : dinf z (up (hS S) S.mT (S.k + 1) 0 y) ≤ 3 * hS S + 1) :
      ‖Ds1 (aC s.fine) U A z‖ ≤ 4 * localFormNorm s.fine U β A w := by
    have hz' (κ : Fin 4) : dinf (z - unit _ κ) (up (hS S) S.mT (S.k + 1) 0 y) ≤ 4 * hS S + 1 :=
      (dinf_triangle _ z _).trans ((add_le_add (dinf_sub_unit z κ) hz).trans (by omega))
    refine norm_Ds1_le_of_gradU (fun κ ↦ ?_) fun κ ↦ hA.gradient (κ, κ) _
      (mem_shellSites_of_dinf s.fine hR w.2 hy' ((hz' κ).trans (by change _ ≤ 2 * S.L; omega))
        (.inl ((hz' κ).trans_lt (by change _ < 2 * S.L; omega))))
    exact (congrArg IsU (H.eqOn (κ, z - unit _ κ) (mem_bondsIn.2
      ⟨H.collar y hy _ ((hz' κ).trans (by omega)), by
        rw [sub_add_cancel]; exact H.collar y hy _ (hz.trans (by omega))⟩))).mpr
      (H.isGaugeField κ _)
  have key := hQ (m := S.mT) (j := 0) hk hn H hω₀ hωc (f := Ds1 (aC s.fine) U A) (y := y) μ hy hf
    fun z hz γ hγ ↦ hK.oscillation A w y hx _ z (by simp) hz γ hγ
  have hωw : ω ≤ 6 * (2 * hS S + 1 : ℕ) * shellWeight S.L β (s.formShell w) := by
    rw [← hL]
    exact (le_mul_of_one_le_right hω₀ (one_le_pow₀ hL₁)).trans
      (mul_pow_le_shellWeight hL₁ hβ.2.le (hsc w) hω)
  have e₁ : firstAverage (fun _ ↦ True) logM U μ (y.cast e) = _ := Config.cast_apply_cast e _ μ y
  have e₂ (t : Site (nn (hS S) S.mT (S.k + 1) (0 + 1))) :
      firstQp U (Ds1 (aC s.fine) U A) (t.cast e) = _ := Form0.castₗ_apply_cast e _ t
  have e₃ : y.cast e + unit (SequenceAverages.N0 S) μ = (y + unit _ μ).cast e :=
    (Site.cast_add_unit e y μ).symm
  have lhs {a a' : (Mat)ˣ} {b b' c c' : Mat} (ha : a = a') (hb : b = b') (hc : c = c') :
      ‖Ad a b - c‖ = ‖Ad a' b' - c'‖ := by rw [ha, hb, hc]
  refine (lhs e₁ ((congrArg (firstQp U (Ds1 (aC s.fine) U A)) e₃).trans (e₂ _)) (e₂ y)).trans_le
    (key.trans ?_)
  calc _ ≤ 2 * (K * shellWeight S.L β (s.formShell w) * localFormNorm s.fine U β A w) +
        C * (6 * (2 * hS S + 1 : ℕ) * shellWeight S.L β (s.formShell w)) *
          (4 * localFormNorm s.fine U β A w) := by gcongr
    _ = _ := by ring

/-! ### Neighbouring blocks -/

/-- The shell of a shared block is the layer of its sites in run A
(Supplement `def:two-local-sequences`). -/
theorem formShell_eq_sc {w : detB s.fine.toDomSeq} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ s.sharedSites w) : s.formShell w = S.toDomSeq.sc x := by
  obtain ⟨y, hy, hw, hx⟩ := hx
  obtain ⟨v, hv, hsc, -⟩ := s.exists_fine_center ⟨y, hy⟩
  rw [show w = v from Subtype.ext (GridMaps.ef_inj (hw.symm.trans hv.symm)), hsc,
    sc_of_mem_blk S ((mem_BD S).mp hy).1 hx]

/-- The spacing of a shared block is that of the layer of its sites in run A
(Supplement `def:two-local-sequences`). -/
theorem formSpacing_eq_sp {w : detB s.fine.toDomSeq} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ s.sharedSites w) : s.formSpacing w = sp S.L S.k (S.toDomSeq.sc x) := by
  obtain ⟨y, hy, hw, hx⟩ := hx
  rw [s.isBlockIndex_coarse.spacing ⟨hy, hw⟩, sc_of_mem_blk S ((mem_BD S).mp hy).1 hx]

/-- The bonds which start on a shared block of a positive shell stay in the domain of run A
(Supplement `prop:form-defect`). -/
theorem add_unit_mem_dir_of_pos_formShell (hh : 4 ≤ hS S) (hR : S.L ≤ S.R * S.L ^ S.mM)
    {w : detB s.fine.toDomSeq} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ s.sharedSites w)
    (hw : 0 < s.formShell w) (μ : Fin 4) : x + unit _ μ ∈ s.dir := by
  obtain ⟨y, rfl⟩ := (Site.castEquiv e₀).surjective x
  rw [Site.castEquiv_apply] at hx ⊢
  have hsc := sc_of_mem_blk s.fine w.2 (s.mem_dir_and_up_mem_fineSites hx).2
  have h₂ : 2 ≤ s.fine.toDomSeq.sc (up (hS S) S.mT (S.k + 1) 0 y) := by
    rw [hsc]
    unfold formShell at hw
    omega
  rw [← Site.cast_add_unit e₀]
  refine s.mem_cast_dir_of_dinf_up hh hR h₂ ?_
  refine (dinf_up_up (Nat.succ_pos S.k) (y + unit _ μ) y).trans_le ?_
  rw [L_eq S]
  have := dinf_add_unit y μ
  nlinarith

/-- The blocks of two sites of run A are at most four units further apart than the sites
([WL] `lem:shell-reduction`, in the distance of run A). -/
theorem formDist_le_dF_add_four {w w' : detB s.fine.toDomSeq}
    {x x' : Site (SequenceAverages.N0 S)} (hx : x ∈ s.sharedSites w) (hx' : x' ∈ s.sharedSites w') :
    s.formDist w w' ≤ S.dF x x' + 4 := by
  obtain ⟨y, hy, hw, hx⟩ := hx
  obtain ⟨y', hy', hw', hx'⟩ := hx'
  have near {y x} (hy : y ∈ BD S s.dir) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y) :
      S.dF y x ≤ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by norm_num) (S.wdist_block_le ((mem_BD S).mp hy).1 hx)
  have hd : s.formDist w w' = S.dF y y' := by
    rw [formDist, ← hw, ← hw']
    rfl
  rw [hd]
  linarith [near hy hx, near hy' hx', S.dF_triangle y x y', S.dF_triangle x x' y', S.dF_comm y' x']

/-- The local norm at the block of a neighbour of a site, by the weighted norm at the block of the
site (Supplement `prop:form-defect`): the distance of the blocks is at most five and the shells
differ by at most one. -/
theorem shellWeight_mul_localFormNorm_le (hR : 1 ≤ S.R * S.L ^ S.mM)
    (U : Config N (SequenceAverages.N0 s.fine)) {β δ₀ : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    (hδ : δ₀ ∈ Set.Icc (0 : ℝ) 1) (A : Form1 N (SequenceAverages.N0 s.fine))
    {w w' : detB s.fine.toDomSeq} {x : Site (SequenceAverages.N0 S)} {μ : Fin 4}
    (hx : x ∈ s.sharedSites w) (hx' : x + unit _ μ ∈ s.sharedSites w') :
    shellWeight S.L β (s.formShell w') * localFormNorm s.fine U β A w' ≤
      3 * (S.L : ℝ) ^ 2 * shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₀ w := by
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  obtain ⟨h₁, h₂⟩ := S.sc_sub_le hR x μ
  have hw := shellWeight_nonneg (β := β) (n := s.formShell w) (zero_le_one.trans hL₁)
  have hg : 0 ≤ gaugeFormNorm s U β A δ₀ w :=
    (localFormNorm_nonneg _ _ _ _ _).trans (s.localFormNorm_le_gaugeFormNorm U β δ₀ A w)
  have hℓ (v) : 0 < s.formSpacing v := SeqDom.sp_pos S.Lpos _
  have hweight : shellWeight S.L β (s.formShell w') ≤
      S.L * shellWeight S.L β (s.formShell w) := by
    refine shellWeight_le_mul_of_le_add_one hL₁ hβ.1 hβ.2 ?_
    rw [s.formShell_eq_sc hx, s.formShell_eq_sc hx']
    exact_mod_cast h₁
  have hspacing : s.formSpacing w' ≤ S.L * s.formSpacing w := by
    rw [s.formSpacing_eq_sp hx, s.formSpacing_eq_sp hx', ← SeqDom.sp_succ]
    exact S.sp_mono h₂
  have hdist : s.formDist w w' ≤ 5 := by
    have : S.dF x (x + unit _ μ) ≤ 1 := (S.dF_le_d1 x (x + unit _ μ)).trans
      (by exact_mod_cast WalkLocal.d1_add_unit_le x μ)
    linarith [s.formDist_le_dF_add_four hx hx']
  have hexp : Real.exp (δ₀ / 81 * s.formDist w w') ≤ 3 := by
    have : δ₀ / 81 * s.formDist w w' ≤ 1 := by
      nlinarith [hδ.1, hδ.2, s.isShellDist_form.nonneg w w']
    exact (Real.exp_le_exp.2 this).trans Real.exp_one_lt_three.le
  have hnorm : localFormNorm s.fine U β A w' ≤ 3 * S.L * gaugeFormNorm s U β A δ₀ w := by
    have h := le_weightedShellNorm s.formDist s.formSpacing (δ₀ / 81)
      (localFormNorm s.fine U β A) w w'
    change _ ≤ gaugeFormNorm s U β A δ₀ w at h
    have e : localFormNorm s.fine U β A w' = Real.exp (δ₀ / 81 * s.formDist w w') *
        (s.formSpacing w' / s.formSpacing w) * (Real.exp (-(δ₀ / 81 * s.formDist w w')) *
          (s.formSpacing w / s.formSpacing w') * localFormNorm s.fine U β A w') := by
      rw [Real.exp_neg]
      have := (hℓ w).ne'
      have := (hℓ w').ne'
      field_simp
    rw [e]
    have hl := localFormNorm_nonneg s.fine U β A w'
    have := hℓ w
    have := hℓ w'
    exact mul_le_mul (mul_le_mul hexp ((div_le_iff₀ (hℓ w)).2 hspacing) (by positivity)
      (by norm_num)) h (by positivity) (by positivity)
  calc _ ≤ S.L * shellWeight S.L β (s.formShell w) * (3 * S.L * gaugeFormNorm s U β A δ₀ w) :=
        mul_le_mul hweight hnorm (localFormNorm_nonneg _ _ _ _ _) (by positivity)
    _ = _ := by ring

/-! ### The difference of the residual -/

section Residual

variable [NeZero N] {G : GaugeGroup N}

/-- The bound of `a₀ D_Ũ r_A` in Supplement `prop:form-defect`, with the shell weight and the
weighted norm, for every form `A` of run B and every bond which starts on a shared block. -/
def HasResidualDifference (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))
    (β δ₀ C : ℝ) : Prop :=
  ∀ (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq),
    ∀ x ∈ s.sharedSites w, ∀ μ,
      sp S.L S.k 0 * ‖D0 (aC S) (firstAverage (fun _ ↦ True) logM U)
        (s.coarseResidual hG U A) μ x‖ ≤
          C * shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₀ w

omit s [NeZero N] in
/-- The spacing times a covariant difference (Core `eq:forward-difference`). -/
theorem sp_mul_norm_D0 {n : ℕ} [NeZero n] (V : Config N n) (f : Form0 N n) (μ : Fin 4)
    (x : Site n) :
    sp S.L S.k 0 * ‖D0 (aC S) V f μ x‖ = ‖Ad (V μ x) (f (x + unit _ μ)) - f x‖ := by
  have h₀ : 0 < a0 S := a0_pos S
  have h : sp S.L S.k 0 = a0 S := by rw [sp, pow_zero, one_mul]
  rw [D0, Dfw, norm_smul, norm_inv, aC, Complex.norm_real, Real.norm_of_nonneg h₀.le, h,
    mul_inv_cancel_left₀ h₀.ne']

/-- The residual of run A is the source less its projection on the domain, and zero elsewhere
(Supplement `prop:form-defect`). -/
theorem coarseResidual_apply_of_mem (hG : G.LieInput) (U : Config N (SequenceAverages.N0 s.fine))
    (A : Form1 N (SequenceAverages.N0 s.fine)) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ s.dir) :
    s.coarseResidual hG U A x = piProj hG (Ds1 (aC S) (firstAverage (fun _ ↦ True) logM U)
      (s.restrictQ U A) x) - s.coarseProjection hG U A x :=
  congrArg (· - s.coarseProjection hG U A x) (Set.indicator_of_mem hx fun y ↦
    piProj hG (Ds1 (aC S) (firstAverage (fun _ ↦ True) logM U) (s.restrictQ U A) y))

/-- The projection `φ_A` in Supplement `prop:form-defect`: the spacing `a₀` in place of that of the
block gains the factor `L^{-n}`, which is at most the shell weight. -/
theorem HasOneRunResidualBounds.sp_mul_norm_D0_coarseProjection_le {s : S.IsLocalShift}
    {hG : G.LieInput}
    {U : Config N (SequenceAverages.N0 s.fine)} {D : Set (Site (SequenceAverages.N0 s.fine))}
    {β δ₀ C : ℝ} (h : s.HasOneRunResidualBounds hG U D β δ₀ C) (hβ : β ≤ 1)
    (A : Form1 N (SequenceAverages.N0 s.fine)) {w : detB s.fine.toDomSeq}
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ s.sharedSites w) (μ : Fin 4) :
    sp S.L S.k 0 * ‖D0 (aC S) (firstAverage (fun _ ↦ True) logM U)
        (s.coarseProjection hG U A) μ x‖ ≤
      C * shellWeight S.L β (s.formShell w) * gaugeFormNorm s U β A δ₀ w := by
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hw := shellWeight_nonneg (β := β) (n := s.formShell w) (zero_le_one.trans hL₁)
  have hsp : sp S.L S.k 0 ≤ shellWeight S.L β (s.formShell w) * s.formSpacing w := by
    have h₀ := (SeqDom.sp_pos (k := S.k) S.Lpos 0).le
    have e : s.formSpacing w = (S.L : ℝ) ^ ((S.toDomSeq.sc x : ℕ) : ℝ) * sp S.L S.k 0 := by
      rw [s.formSpacing_eq_sp hx, Real.rpow_natCast]
      simp only [sp, pow_zero, one_mul]
    rw [e, s.formShell_eq_sc hx, shellWeight_of_nonneg (Nat.cast_nonneg _), ← mul_assoc,
      ← Real.rpow_add (by linarith), Int.cast_natCast]
    refine le_mul_of_one_le_left h₀ (Real.one_le_rpow hL₁ ?_)
    nlinarith [(Nat.cast_nonneg (S.toDomSeq.sc x) : (0 : ℝ) ≤ _)]
  have hb := (le_add_of_nonneg_left (norm_nonneg _)).trans (h.coarseProjection A w x hx μ)
  calc _ ≤ shellWeight S.L β (s.formShell w) * s.formSpacing w * _ :=
        mul_le_mul_of_nonneg_right hsp (norm_nonneg _)
    _ ≤ shellWeight S.L β (s.formShell w) * (C * gaugeFormNorm s U β A δ₀ w) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hb hw
    _ = _ := by ring

variable {s} in
/-- **The covariant difference of the residual of run A** (Supplement `prop:form-defect`), from the
difference of `Q'₁ f_B`, the defect of the divergence at the two ends of the bond, and the bounds
of one run. On a bond which leaves the domain the residual itself is enough, since the block lies
in shell zero. -/
theorem HasOneRunResidualBounds.hasResidualDifference {hG : G.LieInput}
    {U : Config N (SequenceAverages.N0 s.fine)} {D : Set (Site (SequenceAverages.N0 s.fine))}
    {β δ₀ C₁ C₂ C₃ : ℝ} (h : s.HasOneRunResidualBounds hG U D β δ₀ C₁)
    (he : s.HasDivergenceDefect U β C₂)
    (hq : ∀ (A : Form1 N (SequenceAverages.N0 s.fine)) (w : detB s.fine.toDomSeq),
      ∀ x ∈ s.sharedSites w, ∀ μ,
        ‖Ad (firstAverage (fun _ ↦ True) logM U μ x)
            (firstQp U (Ds1 (aC s.fine) U A) (x + unit _ μ)) -
          firstQp U (Ds1 (aC s.fine) U A) x‖ ≤
        C₃ * shellWeight S.L β (s.formShell w) * localFormNorm s.fine U β A w)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hh : 4 ≤ hS S) (hR : S.L ≤ S.R * S.L ^ S.mM)
    (hβ : β ∈ Set.Icc (0 : ℝ) 1) (hδ : δ₀ ∈ Set.Icc (0 : ℝ) 1)
    (hU : ∀ x ∈ s.dir, ∀ μ, firstAverage (fun _ ↦ True) logM U μ x ∈ G.carrier) :
    s.HasResidualDifference hG U β δ₀ (√N * (C₃ + C₂ + 3 * (S.L : ℝ) ^ 2 * C₂) + C₁) := by
  intro A w x hx μ
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  let W : Config N (SequenceAverages.N0 S) := firstAverage (fun _ ↦ True) logM U
  let R := s.coarseResidual hG U A
  let φ := s.coarseProjection hG U A
  set ϖ := shellWeight S.L β (s.formShell w)
  set g := gaugeFormNorm s U β A δ₀ w
  have hϖ : 0 ≤ ϖ := shellWeight_nonneg (zero_le_one.trans hL₁)
  have hloc : localFormNorm s.fine U β A w ≤ g := s.localFormNorm_le_gaugeFormNorm U β δ₀ A w
  have hg : 0 ≤ g := (localFormNorm_nonneg _ _ _ _ _).trans hloc
  have hxD : x ∈ s.dir := by
    obtain ⟨y, hy, -, hxy⟩ := hx
    exact ((mem_BD S).mp hy).2 x hxy
  have hW : W μ x ∈ G.carrier := hU x hxD μ
  have hWu : IsU (W μ x) := G.unitary _ hW
  suffices key : ‖Ad (W μ x) (R (x + unit _ μ)) - R x‖ ≤
      (√N * (C₃ + C₂ + 3 * (S.L : ℝ) ^ 2 * C₂) + C₁) * ϖ * g from
    (sp_mul_norm_D0 _ _ μ x).trans_le key
  by_cases hx' : x + unit _ μ ∈ s.dir
  swap
  · -- The bond leaves the domain, so its block lies in shell zero.
    have hϖ₁ : ϖ = 1 := by
      refine shellWeight_of_nonpos (not_lt.1 fun hn ↦ hx' ?_)
      exact s.add_unit_mem_dir_of_pos_formShell hh hR hx hn μ
    rw [show R (x + unit _ μ) = 0 from s.coarseResidual_apply_of_notMem hG U A hx',
      BlockAverageTransports.Ad_zero, zero_sub, norm_neg, hϖ₁, mul_one]
    refine (h.coarse A w x hx).trans (mul_le_mul_of_nonneg_right ?_ hg)
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨w', hw'⟩ := s.exists_mem_sharedSites hx'
  let f := Ds1 (aC S) W (s.restrictQ U A)
  let q := firstQp U (Ds1 (aC s.fine) U A)
  have hdef₁ : ‖f x - q x‖ ≤ C₂ * ϖ * g :=
    (he A w x hx).trans (mul_le_mul_of_nonneg_left hloc (by positivity))
  have hdef₂ : ‖f (x + unit _ μ) - q (x + unit _ μ)‖ ≤ 3 * (S.L : ℝ) ^ 2 * C₂ * ϖ * g := by
    refine (he A w' _ hw').trans ?_
    have := mul_le_mul_of_nonneg_left (s.shellWeight_mul_localFormNorm_le (S.Lpos.trans_le hR) U
      hβ hδ A hx hw') hC₂
    linarith
  have hf : ‖Ad (W μ x) (f (x + unit _ μ)) - f x‖ ≤
      (C₃ + C₂ + 3 * (S.L : ℝ) ^ 2 * C₂) * ϖ * g := by
    have e : Ad (W μ x) (f (x + unit _ μ)) - f x =
        (Ad (W μ x) (q (x + unit _ μ)) - q x) +
          (Ad (W μ x) (f (x + unit _ μ) - q (x + unit _ μ)) - (f x - q x)) := by
      rw [Ad_sub]
      abel
    have hmain := (hq A w x hx μ).trans
      (mul_le_mul_of_nonneg_left hloc (mul_nonneg hC₃ hϖ))
    rw [e]
    refine (norm_add_le_of_le hmain ((norm_sub_le _ _).trans (add_le_add
      ((SupportCont.opNorm_Ad_unitary hWu _).trans_le hdef₂) hdef₁))).trans_eq ?_
    ring
  have hφ := h.sp_mul_norm_D0_coarseProjection_le hβ.2 A hx μ
  replace hφ : ‖Ad (W μ x) (φ (x + unit _ μ)) - φ x‖ ≤ C₁ * ϖ * g :=
    (sp_mul_norm_D0 _ _ μ x).symm.trans_le hφ
  have e : Ad (W μ x) (R (x + unit _ μ)) - R x =
      piProj hG (Ad (W μ x) (f (x + unit _ μ)) - f x) -
        (Ad (W μ x) (φ (x + unit _ μ)) - φ x) := by
    rw [show R x = piProj hG (f x) - φ x from s.coarseResidual_apply_of_mem hG U A hxD,
      show R (x + unit _ μ) = piProj hG (f (x + unit _ μ)) - φ (x + unit _ μ) from
        s.coarseResidual_apply_of_mem hG U A hx',
      Ad_sub, WalkFamilies.proj_sub', proj_Ad_of_mem_lieCStabilizer hG
        (GaugeGroup.carrier_le_lieCStabilizer hW)]
    abel
  rw [e]
  refine (norm_sub_le_of_le ((WalkGSeries.norm_piProj_le hG _).trans
    (mul_le_mul_of_nonneg_left hf (Real.sqrt_nonneg _))) hφ).trans_eq ?_
  ring

end Residual

end Lattices.SeqDom.IsLocalShift

namespace WilsonLoop

/-- **The covariant difference of the residual of run A** on the local cubes of Supplement
`prop:form-defect`. The rate may be any number below the threshold, and the constant precedes the
Hölder exponent. -/
theorem exists_hasResidualDifference {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]
    (hG : G.LieInput) (L : ℕ) (hodd : Odd L) (hL : 28 ≤ L) :
    ∃ (m₀ e₀ d₀ : ℕ) (α r : ℝ), 0 < α ∧ 0 < r ∧ ∀ δ₀ ∈ Set.Ioc (0 : ℝ) (min 1 r),
      ∃ C : ℝ, 0 < C ∧ ∀ β ∈ Set.Ioo (0 : ℝ) 1,
        OnLocalCubes G L (m₀ + 1) e₀ d₀ α δ₀ fun b t U _ ↦ b ≤ 4 →
          t.HasResidualDifference hG U β δ₀ C := by
  obtain ⟨m₁, e₁, d₁, α₁, r, hα₁, hr, H₁⟩ := exists_hasOneRunResidualBounds hG L hodd hL
  obtain ⟨m₂, e₂, d₂, α₂, C₂, hα₂, hC₂, H₂⟩ := exists_hasDivergenceDefect G L hodd hL
  obtain ⟨α₃, K, hα₃, hK, H₃⟩ := exists_hasDivergenceBounds G L hodd hL
  obtain ⟨α₄, C₃, hα₄, hC₃, H₄⟩ :=
    SeqDom.IsLocalShift.exists_norm_Ad_firstQp_Ds1_sub_le N ((L - 1) / 2) (by omega)
  let α := min (min α₁ α₂) (min α₃ α₄)
  refine ⟨max m₁ m₂, max 2 (max e₁ e₂), max d₁ d₂, α, r, by positivity, hr, fun δ₀ hδ ↦ ?_⟩
  obtain ⟨C₁, hC₁, H₁⟩ := H₁ δ₀ hδ
  refine ⟨√N * (2 * K + C₃ + C₂ + 3 * (L : ℝ) ^ 2 * C₂) + C₁, by positivity, fun β hβ ↦ ?_⟩
  intro S hSL s e m b hme heM j hj hj₀ c U hm he hd hT hw hl hsU hsV hb
  have cubes {P} {m' e' d' : ℕ} {a : ℝ} (hm' : m' ≤ m) (he' : e' ≤ e) (hd' : d' ≤ S.mM)
      (ha : α ≤ a) (H : OnLocalCubes G L m' e' d' a δ₀ P) :=
    H.mono hm' he' hd' ha S hSL s e m b hme heM j hj hj₀ c U le_rfl le_rfl le_rfl hT hw hl hsU hsV
  have h₁ := cubes (by omega) (by omega) (by omega)
    ((min_le_left _ _).trans (min_le_left _ _)) (H₁ β hβ) hb
  have h₂ := cubes (by omega) (by omega) (by omega)
    ((min_le_left _ _).trans (min_le_right _ _)) (H₂ β hβ δ₀ hδ.1) hb
  have h₃ := cubes (by omega) (by omega) (by omega)
    ((min_le_right _ _).trans (min_le_left _ _)) (H₃ β hβ δ₀) hb
  obtain ⟨hR, j', hU, hsc⟩ := cubes (by omega) (by omega) (by omega)
    ((min_le_right _ _).trans (min_le_right _ _)) (onLocalCubes_isSmallNearCut G L α₄ δ₀) hb
  obtain ⟨-, hE, hΩ⟩ := cubes (by omega) (by omega) (Nat.zero_le _) le_rfl
    (onLocalCubes_isSmallNear G L (by omega) α δ₀)
  have h₄ := H₄ β hβ _ (by subst hSL; rfl) _ hR G j' U hU hsc K h₃
  subst hSL
  have hh : 4 ≤ (S.L - 1) / 2 := by omega
  refine h₁.hasResidualDifference h₂ h₄ hC₂.le (by positivity) hh hR
    (Set.Ioo_subset_Icc_self hβ) ⟨hδ.1.le, hδ.2.trans (min_le_left _ _)⟩ fun x hx μ ↦ ?_
  rw [← hE] at hx
  exact hΩ.mem_carrier (mem_nearD_of_mem hx) ⟨x, hx, dinf_add_unit x μ⟩

end WilsonLoop

end CoreLean
