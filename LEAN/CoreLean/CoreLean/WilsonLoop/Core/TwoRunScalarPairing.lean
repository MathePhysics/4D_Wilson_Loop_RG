module

public import CoreLean.WilsonLoop.Core.TranslatedTransports
public import CoreLean.WilsonLoop.Core.TwoRunCurlPairing
public import CoreLean.WilsonLoop.Lattice.StairTransport
import CoreLean.LocalUnitsProof
import CoreLean.WilsonLoop.Core.ArtefactIncrementBound
import CoreLean.WilsonLoop.Core.AverageDivergence
import CoreLean.WilsonLoop.Core.GradientMeanAverage
import CoreLean.WilsonLoop.Core.RegularRealPoints
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.StraightLiftPerturbation
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunWeightCutoff

/-!
# Pairing the scalar entry on two lattices

## Main statement

`TwoRunStep.exists_pair_scalar_sub_le` bounds the scalar contribution to the comparison of
`μ₂` in Supplement `prop:two-run-gradients`.

## Implementation notes

Transpose the two gradients and the scalar average. At each fine site compare the incoming
differences of the test field and its average directly. The transported mean of fine gradients
from `lem:regular-averages` (ii) accounts for the cancellation in `lem:divergence-relations`.
One-bond Hölder increments control the oscillation along the paths of the mean, the coarse
bond and the scalar lift. The final pairing uses the fine volume sum of the decay weight.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
noncomputable section

namespace CoreLean.WilsonLoop.TwoRunNumbers

/-- The Hölder exponent of run B in Supplement `def:two-run-families` is strictly below one. -/
theorem β₀_lt_one (ν : TwoRunNumbers) : ν.β₀ < 1 := by
  unfold β₀
  linarith [ν.β_lt_one]

end CoreLean.WilsonLoop.TwoRunNumbers

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal
  PairConcrete ConcretePairing LatticePaths BlockHolonomies RelativeAverage RegularAverages
  Blocks SmallFieldBlocks Transports BlockPaths SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

@[deprecated (since := "2027-01-01")]
alias norm_Ad_stair_sub := BlockHolonomies.norm_Ad_hol_stair_sub_le

/-- A bond read by an average one step from `y` in Supplement `prop:two-run-gradients`
starts at most `5h + 2` fine steps from the centre of the block of `y`. -/
private theorem dinf_le_of_boxBond_near {h m k j : ℕ} (hj : j < k)
    {p y : Site (nn h m k (j + 1))} (hp : dinf p y ≤ 1) {i l : Fin 4} {z : Site (nn h m k j)}
    (hz : BoxBond (up h m k j p) h i l z) :
    dinf z (up h m k j y) ≤ 5 * h + 2 := by
  have h₁ := (dinf_up_le hj p y).trans (Nat.mul_le_mul_left _ hp)
  exact (dinf_triangle z (up h m k j p) _).trans
    ((Nat.add_le_add (dinf_le_of_inBoxB_up hz.1) h₁).trans (by omega))

/-- For a regular average with sufficiently small `ω`, the diagonal forward difference of
`Qstep` applied to `w` at `y` differs from the corresponding fine difference at the block
centre by at most `C * δ`. The comparison via the gradient mean of Supplement
`lem:regular-averages` (ii) uses a bound `M` on `w` within radius `5 * h + 2` and a bound
`δ` on one-bond covariant increments of that fine difference within radius `5 * h`,
with `ω * M ≤ ‖a‖ * δ`. -/
theorem exists_norm_Dfw_Qstep_sub_at_le (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k →
      2 * (6 * ((2 * h + 1 : ℕ) : ℤ)) + 2 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)} {V : Config N (nn h m k (j + 1))} {X Y ω},
      IsRegularAverage G U V X Y ω → ω ≤ c →
      ∀ {y : Site (nn h m k (j + 1))} {i : Fin 4}, y ∈ X → y + unit _ i ∈ X →
      ∀ {a : ℂ}, a ≠ 0 → ∀ (w : Form1 N (nn h m k j)) {M δ : ℝ}, 0 ≤ M → 0 ≤ δ → ω * M ≤ ‖a‖ * δ →
      (∀ l z, dinf z (up h m k j y) ≤ 5 * h + 2 → ‖w l z‖ ≤ M) →
      (∀ l z, dinf z (up h m k j y) ≤ 5 * h →
        ‖Ad (U l z) (Dfw a U i (w i) (z + unit _ l)) - Dfw a U i (w i) z‖ ≤ δ) →
      ‖Dfw (((2 * h + 1 : ℕ) : ℂ) * a) V i (Qstep h m k j U w i) y -
        Dfw a U i (w i) (up h m k j y)‖ ≤ C * δ := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_Dfw_Qstep_sub_gradMean_le G hGc h
  refine ⟨c, C + 4 * (5 * h : ℕ), hc, by positivity, ?_⟩
  intro m k j hj hn U V X Y ω hV hω y i hy hy' a ha w M δ hM hδ hscale hw hd
  -- Cut the test field to the box read by the two averages.
  let B : Form1 N (nn h m k j) := fun l z ↦
    if dinf z (up h m k j y) ≤ 5 * h + 2 then w l z else 0
  have hB (l z) : ‖B l z‖ ≤ M := by
    unfold B
    split_ifs with hz
    · exact hw l z hz
    · rwa [norm_zero]
  have hQ (p) (hp : dinf p y ≤ 1) : Qstep h m k j U w i p = Qstep h m k j U B i p := by
    rw [Qstep_apply, Qstep_apply]
    exact Qlin_congr (by omega) (fun _ _ _ ↦ rfl) fun _ _ hz ↦
      (ite_eq_left (dinf_le_of_boxBond_near hj hp hz)).symm
  have hE := H hj hn (A := B) (y := y) (fun l z _ _ ↦ ⟨hV.isGField l z, hB l z⟩)
    hV.nonneg hω hM (hV.plaq_le.mono (by
      rintro _ ⟨v, hv, rfl⟩
      exact hV.ofs_mem hy fun σ ↦ by have := hv σ; dsimp only at this; omega) le_rfl)
    (ν := i) (hV.avg_eq i y hy hy')
  have he : Dfw 1 V i (Qstep h m k j U w i) y = Dfw 1 V i (Qstep h m k j U B i) y := by
    rw [Dfw, Dfw, hQ _ (dinf_add_unit y i), hQ y (by simp)]
  have hg : gradMean 1 U w i i y = gradMean 1 U B i i y :=
    gradMean_congr _ (fun _ _ ↦ rfl) fun z hz ↦ (ite_eq_left
      ((mem_siteBox.mp hz).trans (by omega))).symm
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (gradMean a U w i i y) _).trans (add_le_add ?_ ?_)
  · rw [norm_Dfw_sub_gradMean_eq ha, he, hg]
    have hL : (1 : ℝ) ≤ (2 * h + 1 : ℕ) := by exact_mod_cast Nat.succ_pos (2 * h)
    rw [div_le_iff₀ (by positivity)]
    refine hE.trans ?_
    calc
      _ = C * (ω * M) := mul_assoc _ _ _
      _ ≤ C * (‖a‖ * δ) := by gcongr
      _ = C * δ * (1 * ‖a‖) := by ring
      _ ≤ _ := by gcongr
  unfold gradMean
  refine Finset.norm_inv_smul_sum_sub_le (by rw [card_gradSamples]; positivity) rfl fun s hs ↦ ?_
  refine norm_Ad_hol_stair_sub_le hV.isGField.gauge _ ?_ (List.Perm.refl _) hδ hd
  intro σ
  have := (gradOffset_bounds (ν := i) (κ := i) hs).2 σ
  omega

omit [NeZero N] in
/-- The fine segment traversing a coarse bond backwards in Supplement
`prop:two-run-gradients`. -/
private theorem norm_Ad_seg_sub {h m k j : ℕ} (hj : j < k) {U : Config N (nn h m k j)}
    (hU : U.IsGaugeField) (f : Form0 N (nn h m k j)) (y : Site (nn h m k (j + 1))) (i : Fin 4)
    {δ : ℝ} (hd : ∀ l z, dinf z (up h m k j y) ≤ 2 * h + 1 →
      ‖Ad (U l z) (f (z + unit _ l)) - f z‖ ≤ δ) :
    ‖Ad (U.hol (seg i false (up h m k j y) (2 * h + 1))) (f (up h m k j (y - unit _ i))) -
      f (up h m k j y)‖ ≤ (2 * h + 1 : ℕ) * δ := by
  have hγ := chain_seg i false (2 * h + 1) (up h m k j y)
  have hp := path_cov_sum hU f (X := {z | dinf z (up h m k j y) ≤ 2 * h + 1})
    (fun l z hz _ ↦ hd l z hz) (RetainedSmallField.chain_isPath' hγ) fun b hb ↦ by
      have H := (IsRegularAverage.dinf_le_length_of_chain _ _ hγ).1 b hb
      rwa [length_seg] at H
  rw [← SFBounds.endpt_eq_pend, endpt_seg, length_seg, ← up_plus hj ⟨y, i, false⟩] at hp
  exact hp

omit [NeZero N] in
/-- In Supplement `prop:two-run-gradients` the block transport and the coarse link
can each be compared with the transport along a fine path. -/
private theorem norm_Ad_sub_of_path {n : ℕ} [NeZero n] {U : Config N n} (hU : U.IsGaugeField)
    {W : Matˣ} (hW : IsU W) {γ : List (Bond n)} {b ω δ D : ℝ} (hb : 0 ≤ b)
    (he : ‖(W : Mat) - U.hol γ‖ ≤ b * ω) {X Y : Mat} (hX : ω * ‖X‖ ≤ δ)
    (hp : ‖Ad (U.hol γ) X - Y‖ ≤ D * δ) : ‖Ad W X - Y‖ ≤ (2 * b + D) * δ := by
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add
    ((norm_Ad_sub_Ad_le hW (hol_isU hU γ) X).trans ?_) hp)
  calc
    _ ≤ 2 * (b * ω) * ‖X‖ := by gcongr
    _ = 2 * b * (ω * ‖X‖) := by ring
    _ ≤ _ := by gcongr

/-- At every fine site of the block of `y`, the divergence of `w` differs from the block lift
of the divergence of its regular average by at most `C * δ`. For sufficiently small `ω`,
the bounds on `w`, its diagonal forward differences weighted by `ω` and their unweighted
covariant increments are needed only within radius `7 * h + 3` of the block centre.
This estimates the divergence term of Supplement `prop:two-run-gradients` directly, using
`lem:regular-averages` (ii) for the cancellation in `lem:divergence-relations`. -/
theorem exists_norm_Ds1_sub_blockLift_le (hGc : IsClosed G.mats) (h : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k →
      2 * (6 * ((2 * h + 1 : ℕ) : ℤ)) + 2 ≤ nn h m k j →
      ∀ {U : Config N (nn h m k j)} {V : Config N (nn h m k (j + 1))}
        {y : Site (nn h m k (j + 1))} {Y ω},
      IsRegularAverage G U V (siteBox y 1) Y ω → ω ≤ c →
      ∀ {a : ℂ}, a ≠ 0 → ∀ (w : Form1 N (nn h m k j)) {M δ : ℝ}, 0 ≤ M → 0 ≤ δ → ω * M ≤ ‖a‖ * δ →
      (∀ i z, dinf z (up h m k j y) ≤ 7 * h + 3 → ‖w i z‖ ≤ M ∧
        ω * ‖Dfw a U i (w i) z‖ ≤ δ ∧
        ∀ l, ‖Ad (U l z) (Dfw a U i (w i) (z + unit _ l)) - Dfw a U i (w i) z‖ ≤ δ) →
      ∀ x : Pts h, ‖(Ds1 a U w - blockLift h m k j U
        (Ds1 (((2 * h + 1 : ℕ) : ℂ) * a) V (Qstep h m k j U w)))
          (ofs (up h m k j y) (offP h x))‖ ≤ C * δ := by
  have := RetainedUnit.compactSpace_carrier G hGc
  have hLie := GaugeGroup.lieInput_of_isClosed hGc
  obtain ⟨r, hr⟩ := G.exists_isLogRadius
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_Dfw_Qstep_sub_at_le G hGc h
  let L := 2 * h + 1
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.succ_pos (2 * h)
  let K := 12 * Real.sqrt N * (L : ℝ) ^ 2
  let J := 2 * Real.pi * Real.sqrt N * (L : ℝ) ^ 2
  have hR := GaugeGroup.meanRadiusOf_pos hr.pos
  refine ⟨min c (GaugeGroup.meanRadiusOf r / (Real.sqrt N * (4 * (L : ℝ) ^ 2))),
    4 * ((1 + (2 * K + 4 * h)) + ((2 * J + L) + C)), by positivity, by positivity, ?_⟩
  intro m k j hj hn U V y Y ω hV hω a ha w M δ hM hδ hscale hw x
  obtain ⟨hωc, hωr⟩ := le_min_iff.mp hω
  rw [le_div_iff₀ (by positivity), mul_comm, mul_assoc] at hωr
  let o := up h m k j y
  let z := ofs o (offP h x)
  have hz : dinf z o ≤ h := GridMaps.dinf_ofs_self_le o fun l ↦ abs_le.mpr (offP_inM h x l)
  have hy := self_mem_siteBox y 1
  have hU := hV.isGField.gauge
  have hB := hV.plaqBoundHS_regB hy
  have hu := isU_trans_of_plaqBoundHS hV.isGField hB hV.nonneg hLie hr hωr x
  have he := norm_trans_sub_holG_le hU hB hV.nonneg
    (hωr.trans (GaugeGroup.meanRadiusOf_le_inv_1024 _)) x
  rw [Pi.sub_apply, blockLift_apply_ofs hj, ← SupportCont.opNorm_Ad_unitary hu, Ad_sub,
    ← Ad_mul, mul_inv_cancel, Ad_one, Ds1, Ds1, Ad_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le _ fun i _ ↦ show _ ≤
      ((1 + (2 * K + 4 * h)) + ((2 * J + L) + C)) * δ from ?_).trans_eq
    (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_assoc])
  let f := Dfw a U i (w i)
  -- The incoming fine difference, transported from the point of the block.
  have hstep := (hw i (z - unit _ i) ((dinf_triangle _ z o).trans (by
    have := dinf_self_sub_unit z i
    rw [dinf_comm _ z]; omega))).2.2 i
  rw [sub_add_cancel] at hstep
  have hx : ‖Ad (U i (z - unit _ i))⁻¹ (f (z - unit _ i)) - f z‖ ≤ δ := by
    rw [← SupportCont.opNorm_Ad_unitary (hU i (z - unit _ i)), Ad_sub, ← Ad_mul,
      mul_inv_cancel, Ad_one, norm_sub_rev]
    exact hstep
  have ht : ‖Ad (RelativeAverage.trans U o h x) (f z) - f o‖ ≤ (2 * K + 4 * h) * δ :=
    norm_Ad_sub_of_path hU hu (by positivity : 0 ≤ K) he (hw i z
      (hz.trans (by omega))).2.1
      (norm_Ad_hol_stair_sub_le hU f (offP_inM h x) (ordG_perm h x (firstG h x)) hδ
        fun l v hv ↦ (hw i v (by omega)).2.2 l)
  -- Compare the incoming coarse link with its straight fine segment.
  let p := y - unit _ i
  have hp : p ∈ siteBox y 1 := mem_siteBox.mpr ((dinf_comm _ _).trans_le (dinf_self_sub_unit y i))
  have hp' : dinf (up h m k j p) o ≤ L :=
    (dinf_up_le hj p y).trans ((Nat.mul_le_mul_left _ (mem_siteBox.mp hp)).trans_eq (mul_one _))
  obtain ⟨hv, he'⟩ := hV.norm_val_sub_hol_seg_le hj hLie hr (hωr.trans hr.meanRadiusOf_le)
    (b := ⟨y, i, false⟩) hy hp
  have hs : ‖Ad (V i p)⁻¹ (f (up h m k j p)) - f o‖ ≤ (2 * J + L) * δ :=
    norm_Ad_sub_of_path hU hv (by positivity : 0 ≤ J) he' (hw i _ (hp'.trans (by omega))).2.1
      (norm_Ad_seg_sub hj hU f y i fun l v hv' ↦ (hw i v (by omega)).2.2 l)
  have near (v) (hv' : dinf v (up h m k j p) ≤ 5 * h + 2) :
      dinf v o ≤ 7 * h + 3 := (dinf_triangle _ (up h m k j p) _).trans (by omega)
  have hq := H hj hn hV hωc (i := i) hp (by simp [p]) ha w hM hδ hscale
    (fun l v h ↦ (hw l v (near v h)).1)
    (fun l v h ↦ (hw i v (near v (h.trans (by omega)))).2.2 l)
  rw [WalkFamilies.Dbw_eq_neg_Ad_Dfw, WalkFamilies.Dbw_eq_neg_Ad_Dfw, Ad_neg,
    neg_sub_neg, norm_sub_rev, add_mul, add_mul, add_mul (2 * J + L), one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (f o) _).trans (add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ (Ad (RelativeAverage.trans U o h x) (f z)) _).trans
      (add_le_add ?_ ht)) ((norm_sub_le_norm_sub_add_norm_sub _
        (Ad (V i p)⁻¹ (f (up h m k j p))) _).trans (add_le_add ?_ ?_)))
  · rw [← Ad_sub, SupportCont.opNorm_Ad_unitary hu]
    exact hx
  · rwa [norm_sub_rev]
  · change IsU (V i p)⁻¹ at hv
    rw [← Ad_sub, SupportCont.opNorm_Ad_unitary hv, norm_sub_rev]
    exact hq

variable (T : TwoRunStep hG ν)
  (w : Form1 N (SequenceAverages.N0 T.shift.fine))

local notation "Fine" => SequenceAverages.N0 T.shift.fine
local notation "Coarse" => nn (hS T.A) T.A.mT (T.A.k + 1) 1
local notation "centre" => up (hS T.A) T.A.mT (T.A.k + 1) 0
local notation "toA" => nn_succ_succ (hS T.A) T.A.mT T.A.k 0
local notation "V" => Mcfg (hS T.A) T.A.mT (T.A.k + 1) (fun _ ↦ True)
  (fun W ↦ LogM (W : Mat)) 0 T.quadB.U
local notation "Q" => Qstep (hS T.A) T.A.mT (T.A.k + 1) 0 T.quadB.U
local notation "lift₀" => blockLift (hS T.A) T.A.mT (T.A.k + 1) 0 T.quadB.U

/-- The divergence error paired with `ψ` in Supplement `prop:two-run-gradients`. -/
private def scalarError : Form0 N Fine :=
  Ds1 (n := nn (hS T.A) T.A.mT (T.A.k + 1) 0) (aC T.shift.fine) T.quadB.U w -
    lift₀ (Ds1 (aC T.A) V (Q w))

/-- Transpose the scalar average in the second pairing for `μ₂` in Supplement
`prop:two-run-gradients`, using `lem:two-run-averages` (iii). -/
private theorem pair_scalar_sub_eq (ψ : Form0 N Fine) :
    pairForm1 (aC T.shift.fine) w (D0 (aC T.shift.fine) T.quadB.U ψ) -
      pairForm1 (aC T.A) (T.shift.fieldMap T.quadB.U w)
        (D0 (aC T.A) T.quadA.U (T.shift.sourceMap T.quadB.U (0, ψ, 0)).2.1) =
      pairForm0 (aC T.shift.fine) (T.scalarError w) ψ := by
  have hD : Ds1 (aC T.A) T.quadA.U (T.shift.fieldMap T.quadB.U w) =
      Form0.castₗ toA (Ds1 (aC T.A) V (Q w)) := by
    funext x
    obtain ⟨y, rfl⟩ := (Site.cast_surjective toA) x
    rw [Form0.castₗ_apply_cast]
    exact Ds1_castₗ_apply_cast toA _ V (Q w) y
  have ha : aC T.shift.fine * (2 * hS T.A + 1 : ℕ) = aC T.A :=
    (mul_comm _ _).trans T.shift.aC_eq_mul_aC_fine.symm
  have hp := pairForm0_firstLift (h := hS T.A) (m := T.A.mT) (k := T.A.k)
    T.quadB.U (aC T.shift.fine) (Form0.castₗ toA (Ds1 (aC T.A) V (Q w))) ψ
  rw [ha] at hp
  rw [pairForm1_symm, pairForm1_symm (aC T.A), ← D0L_apply, ← D0L_apply,
    D0L_transpose, D0L_transpose, SequenceSymmetry.pairForm0_symm,
    SequenceSymmetry.pairForm0_symm (aC T.A), Ds1L_apply, Ds1L_apply, hD]
  have sub (u v : Form0 N Fine) : pairForm0 (aC T.shift.fine) (u - v) ψ =
      pairForm0 (aC T.shift.fine) u ψ - pairForm0 (aC T.shift.fine) v ψ := by
    rw [map_sub, LinearMap.sub_apply]
  exact (congrArg (pairForm0 (aC T.shift.fine) (Ds1 (aC T.shift.fine) T.quadB.U w) ψ - ·)
    hp.symm).trans (sub _ _).symm

/-- The eight-spacing neighbourhood in Supplement `prop:two-run-gradients`. -/
private theorem dist_fine_le_eight {u z : Site Fine} (hd : dinf u z ≤ 8 * T.A.L) :
    dist (T.shift.fine.ef u) (T.shift.fine.ef z) ≤ 8 * a0 T.A := by
  rw [WalkFamilies.dist_ef_eq, T.shift.a0_eq_mul_a0_fine, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (a0_pos _).le

/-- A nonzero scalar error reads the test field near its support in
Supplement `prop:two-run-gradients`. -/
private theorem near_of_scalarError_ne_zero {Z : Set (Tor (ellT T.A.L T.A.mT))}
    (hw : w ∈ retainedTripleFineSpace (S := T.shift.fine) hG Z) (y : Site Coarse) (x : Pts (hS T.A))
    (he : T.scalarError w (ofs (centre y) (offP (hS T.A) x)) ≠ 0) :
    ∃ p ∈ Z, dist (T.shift.fine.ef (ofs (centre y) (offP (hS T.A) x))) p ≤ 8 * a0 T.A := by
  let z := ofs (centre y) (offP (hS T.A) x)
  have hL := L_eq T.A
  have hz : dinf z (centre y) ≤ hS T.A :=
    GridMaps.dinf_ofs_self_le _ fun l ↦ abs_le.mpr (offP_inM _ x l)
  by_contra hfar
  have hzero (i) (u : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 0))
      (hu : dinf u (centre y) ≤ 5 * hS T.A + 2) : w i u = 0 :=
    ((mem_retainedTripleFineSpace_iff _).mp hw).2 i u fun hi ↦
      hfar ⟨_, hi.1, T.dist_fine_le_eight ((dinf_triangle z (centre y) u).trans
        (by rw [dinf_comm _ u]; omega))⟩
  have hq (i) (p : Site Coarse) (hp : dinf p y ≤ 1) : Q w i p = 0 := by
    exact Qstep_apply_eq_zero T.A.k.succ_pos _ fun l u hu ↦
      hzero l u (dinf_le_of_boxBond_near T.A.k.succ_pos hp hu)
  have hA : Ds1 (aC T.A) V (Q w) y = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Dbw, hq i y (by simp), hq i _ ((dinf_comm _ _).trans_le (dinf_self_sub_unit y i)), Ad]
  have hB : Ds1 (n := nn (hS T.A) T.A.mT (T.A.k + 1) 0)
      (aC T.shift.fine) T.quadB.U w z = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hd := (dinf_triangle (z - unit _ i) z (centre y)).trans
      (Nat.add_le_add ((dinf_comm _ _).trans_le (dinf_self_sub_unit z i)) hz)
    simp [Dbw, hzero i z (by omega), hzero i _ (hd.trans (by omega)), Ad]
  apply he
  change Ds1 (n := nn (hS T.A) T.A.mT (T.A.k + 1) 0) (aC T.shift.fine) T.quadB.U w z -
    lift₀ (Ds1 (aC T.A) V (Q w)) z = 0
  have hblock := blockLift_apply_ofs (h := hS T.A) (m := T.A.mT) T.A.k.succ_pos
    T.quadB.U (Ds1 (aC T.A) V (Q w)) y x
  rw [hA, BlockAverageTransports.Ad_zero] at hblock
  exact sub_eq_zero.mpr (hB.trans hblock.symm)

/-- The curvature collar used for the incoming differences lies in the domain
of Supplement `def:two-run-step` whenever the scalar error is tested near the support. -/
private theorem regularAverage_of_near {Yc : Set (Tor (ellT T.A.L T.A.mT))}
    {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    (hs : T.IsParameter Yc σ s) {y : Site Coarse} {z : Site Fine}
    (hz : dinf z (centre y) ≤ hS T.A)
    (hnear : ∃ p ∈ T.zB Yc σ, dist (T.shift.fine.ef z) p ≤ 8 * a0 T.A) :
    IsRegularAverage (h := hS T.A) (m := T.A.mT) (k := T.A.k + 1) (j := 0) G T.quadB.U
      V (siteBox y 1) (siteBox (centre y) (7 * T.A.L))
      (T.α * (a0 T.shift.fine / T.spacing) ^ 2) := by
  obtain ⟨p, hp, hzp⟩ := hnear
  have hL := L_eq T.A
  refine ⟨T.gauge, mul_nonneg T.α_nonneg (sq_nonneg _), T.curvature.mono ?_ le_rfl,
    ?_, fun i v _ _ ↦ Mcfg_LogM _ _ _ _ _ i v⟩
  · intro u hu
    have hd := mem_siteBox.mp hu
    have hu' := T.dist_fine_le_eight (u := u) (z := z)
      ((dinf_triangle u (centre y) z).trans
        ((Nat.add_le_add hd ((dinf_comm _ _).trans_le hz)).trans (by omega)))
    exact hs.fine_mem_of_dist_zB hp ((dist_triangle _ _ _).trans
      ((add_le_add hu' hzp).trans (by linarith [T.a0_le_spacing_div_four, T.spacing_pos])))
  intro v hv u hu
  have hd := (dinf_up_le T.A.k.succ_pos v y).trans (Nat.mul_le_mul_left _ (mem_siteBox.mp hv))
  exact mem_siteBox.mpr ((dinf_triangle _ (centre v) _).trans
    ((Nat.add_le_add hu hd).trans (by omega)))

variable (hG ν) in
/-- Pointwise scalar error in the units of the common layer, with the decay
needed to sum the pairing in Supplement `prop:two-run-gradients`. -/
private theorem exists_norm_scalarError_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C ≥ 0, ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (y₀ : Bp T.shift.fine), ∀ w ∈ retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ),
      ∀ z, T.scalarError w z ≠ 0 →
        T.spacing ^ 2 * ‖T.scalarError w z‖ ≤ C * T.ε * T.weightedNormB y₀ w * T.decayB y₀ z ∧
        ∃ p ∈ T.zB Yc σ, dist (T.shift.fine.ef z) p ≤ 8 * a0 T.A := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_Ds1_sub_blockLift_le hGc ((ν.L - 1) / 2)
  let E := Real.exp (ν.θ * (16 * ν.L + 4))
  have hE : 0 < E := Real.exp_pos _
  refine ⟨c, hc, C * E, by positivity, ?_⟩
  intro T hT Yc σ s hs y₀ w hw z he
  obtain ⟨⟨y, x⟩, rfl⟩ := (RetainedUnit.blockDec_bijective (hS T.A) T.A.mT
    (T.A.k + 1) 0 T.A.k.succ_pos).2 z
  let z := ofs (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (offP (hS T.A) x)
  have hz : dinf z (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) ≤ hS T.A :=
    GridMaps.dinf_ofs_self_le _ fun l ↦ abs_le.mpr (offP_inM _ x l)
  have hnear := T.near_of_scalarError_ne_zero w hw y x he
  refine ⟨?_, hnear⟩
  rw [← show hS T.A = (ν.L - 1) / 2 by rw [hS, T.L_eq]] at H
  have hn := IsLocalShift.two_mul_add_two_le_N0 (s := T.shift)
    (by have := T.A.one_le_mT; have := T.one_le_n.trans T.n_le; omega)
  have ha := a0_pos T.shift.fine
  have ht := T.spacing_pos
  have hα := T.α_nonneg
  have hε := T.ε_pos
  let P := E * T.weightedNormB y₀ w * T.decayB y₀ z
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg hE.le (T.weightedNormB_nonneg y₀ w))
    (T.decayB_pos y₀ z).le
  have hq := (div_le_one ht).2 T.a0_fine_le_spacing
  have hqε := Real.rpow_le_rpow_of_exponent_ge (div_pos ha ht) hq ν.β₀_lt_one.le
  rw [Real.rpow_one] at hqε
  have hω := (mul_le_of_le_one_right hα (pow_le_one₀ (n := 2) (by positivity) hq)).trans hT
  have hsmall : T.α * (a0 T.shift.fine / T.spacing) ^ 2 ≤
      a0 T.shift.fine / T.spacing * T.ε := by
    rw [sq]
    refine (mul_le_of_le_one_left (by positivity) T.α_le_one).trans ?_
    exact mul_le_mul_of_nonneg_left (hqε.trans T.a0_fine_div_spacing_rpow_le_ε) (by positivity)
  have hscale : T.α * (a0 T.shift.fine / T.spacing) ^ 2 * (P / T.spacing) ≤
      ‖aC T.shift.fine‖ * (P * T.ε / T.spacing ^ 2) := by
    rw [aC, Complex.norm_real, Real.norm_of_nonneg ha.le]
    exact (mul_le_mul_of_nonneg_right hsmall (by positivity)).trans_eq (by field_simp)
  have h := H (m := T.A.mT) T.A.k.succ_pos hn (T.regularAverage_of_near hs hz hnear) hω (aC_ne _) w
    (by positivity) (by positivity) hscale
  have hbound := h (fun i u hu ↦ by
    have hL := L_eq T.A
    obtain ⟨h₀, h₁, h₂⟩ := T.bounds_le_weightedNormB y₀ w z u
      ((dinf_triangle u (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) z).trans
        ((Nat.add_le_add hu ((dinf_comm _ _).trans_le hz)).trans (by omega))) (P := P) le_rfl
    refine ⟨(le_div_iff₀' ht).mpr (h₀ i), ?_, fun l ↦ ?_⟩
    · rw [le_div_iff₀' (by positivity), mul_left_comm, mul_comm P]
      exact mul_le_mul (hsmall.trans (mul_le_of_le_one_left hε.le hq)) (h₁ i i)
        (by positivity) hε.le
    · rw [le_div_iff₀' (by positivity)]
      exact (h₂ i i l).trans (mul_le_mul_of_nonneg_left T.a0_fine_div_spacing_rpow_le_ε hP)) x
  rw [← T.shift.aC_eq_mul_aC_fine] at hbound
  refine (mul_le_mul_of_nonneg_left hbound (sq_nonneg T.spacing)).trans_eq ?_
  unfold P z
  field_simp

variable (hG ν) in
/-- The scalar term in the comparison of the two pairings for `μ₂` in Supplement
`prop:two-run-gradients`. The local bound on the scalar source is assumed here
(expected from `def:two-run-step` for the second entry of the quadruple).
The test field may be any field in the retained fine space of run B. -/
theorem exists_pair_scalar_sub_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (y₀ : Bp T.shift.fine), ∀ w ∈ retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ),
      ∀ (ψ : Form0 N (SequenceAverages.N0 T.shift.fine)) {M : ℝ}, 0 ≤ M →
        (∀ z, (∃ p ∈ T.zB Yc σ, dist (T.shift.fine.ef z) p ≤ 8 * a0 T.A) →
          T.spacing ^ 2 * ‖ψ z‖ ≤ M) →
        ‖pairForm1 (aC T.shift.fine) w (D0 (aC T.shift.fine) T.quadB.U ψ) -
            pairForm1 (aC T.A) (T.shift.fieldMap T.quadB.U w)
              (D0 (aC T.A) T.quadA.U (T.shift.sourceMap T.quadB.U (0, ψ, 0)).2.1)‖ ≤
          C * T.ε * M * T.weightedNormB y₀ w := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_norm_scalarError_le hG ν hGc
  refine ⟨c, hc, C * (Real.exp (2 * ν.θ) * (2 / (1 - Real.exp (-(ν.θ / 4)))) ^ 4),
    by positivity, ?_⟩
  intro T hT Yc σ s hs y₀ w hw ψ M hM hψ
  have hε := T.ε_pos
  have hW := T.weightedNormB_nonneg y₀ w
  have ha := a0_pos T.shift.fine
  rw [T.pair_scalar_sub_eq w ψ, pairForm0, wpair_apply]
  refine (norm_sum_le_of_le _ fun z _ ↦ show _ ≤
    (a0 T.shift.fine / T.spacing) ^ 4 * T.decayB y₀ z * (C * T.ε * M * T.weightedNormB y₀ w)
    from ?_).trans ?_
  · by_cases hz : T.scalarError w z = 0
    · have hd := T.decayB_pos y₀ z
      simp only [hz, zero_mul, ntr, Matrix.trace_zero, mul_zero, norm_zero]
      positivity
    obtain ⟨h₁, h₂⟩ := H T hT Yc σ s hs y₀ w hw z hz
    exact (norm_pow_four_mul_ntr_le ha.le T.spacing_pos h₁ (hψ z h₂)).trans_eq (by ring)
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right (T.sum_decayB_le y₀) (by positivity)).trans_eq (by ring)

end CoreLean.WilsonLoop.TwoRunStep
