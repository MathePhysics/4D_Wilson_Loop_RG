module

public import CoreLean.LocalUnitsProof
public import CoreLean.WalkLocalTransports
public import CoreLean.WalkAverageCharts

@[expose] public section

/-! # `lem:local-units`(ii): the averaging factors

BALABAN_CORE.tex, l. 10045: "The average `Q'` of a `0`-form at a point `y` is a mean of transported values of the form on
the block of `y`, so that `‖Q'(h²u)(y)‖ ≤ 2‖u‖_{∞,Δ(y)} ≤ 2a_jN_y(u)`; and `Q'^*` assigns to a site of the block of `y` the
transported value at `y`."

* The geometry near a cube: the points of `𝐁` in `□̃⁴` have the scale at most `j + 1` (`sc_le_of_near10`), and their
  blocks, and the blocks of the level of their scale at them and at their neighbours, lie in `□̃⁹` (`near_facts`).
* The value of `Q'` at a point of `𝐁` is the mean over its block (`Qd_val`); it vanishes where `h_□` vanishes on the
  block (`Qd_h2_far`), and it reads the configuration on the block only (`Wf_congr_near`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators
open Classical

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The geometry near a cube -/

/-- **The points within `10s_j` of the centre of a cube of `𝒟_j` are not in `Ω_{j+2}`** (the argument of
`notMem_Ω2_of_near`, with the separation `Rs_{j+1} ≥ 12Ls_j > 11s_j`). -/
theorem notMem_Ω2_of_near10 {Sc : Scales} (D : Domains Sc) {q : Sc.Idx} (hI : D.InD q) {z : Fin 4 → ℝ}
    (hz : dT Sc.hℓ z (cen (Sc.s q.1) q.2) < 10 * Sc.s q.1) : z ∉ D.Ω ((q.1 : ℕ) + 2) := by
  obtain ⟨ε, hsub, hnot, -⟩ := hI
  obtain ⟨p, hp, hpn⟩ := Set.not_subset.1 hnot
  have hpc := dT_cen_of_mem Sc hp
  have hs := Sc.s_pos q.1
  have hd : dT Sc.hℓ z p < 11 * Sc.s q.1 := by
    have := dT_triangle Sc.hℓ z (cen (Sc.s q.1) q.2) p
    rw [dT_comm Sc.hℓ (cen (Sc.s q.1) q.2) p] at this
    linarith
  have hR := Sc.hR
  have hL := Sc.L_ge
  have hq := Nat.lt_succ_iff.1 q.1.2
  intro hz2
  rcases Nat.lt_or_ge ((q.1 : ℕ) + 1) Sc.k with h0 | h0
  · have hsep := D.hsep ((q.1 : ℕ) + 1) (by omega) h0 p hpn z hz2
    rw [dT_comm] at hsep
    have h3 : Sc.s q.1 ≤ Sc.s ((q.1 : ℕ) + 1) := Sc.s_mono (by omega)
    have : (11 : ℝ) ≤ Sc.R := by nlinarith
    nlinarith
  · have : D.Ω ((q.1 : ℕ) + 2) ⊆ D.Ω (Sc.k + 1) := D.anti_le (by omega)
    rw [D.hΩk] at this
    exact this hz2

/-- **The scale near a cube of `𝒟_j`**: a site within `10M_wa_j` of the centre has the scale at most `j + 1`. -/
lemma sc_le_of_near10 (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {x : Site (SequenceAverages.N0 S)}
    (hx : dist (S.ef x) (cubeC hM hR (q := q)) < 10 * sM S q.1) : S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := by
  by_contra hc
  have hmem : S.ef x ∈ S.Ω ((q.1 : ℕ) + 2) := (S.toDomSeq.mem_iff x _).2 (by omega)
  refine notMem_Ω2_of_near10 (toDomainsDirichlet S hM hR hD) hq (z := WalkBridge.lift S x) ?_ ?_
  · have e : dT (WalkBridge.toScales S hM hR).hℓ (WalkBridge.lift S x)
        (cen ((WalkBridge.toScales S hM hR).s q.1) q.2) = dist (S.ef x) (cubeC hM hR (q := q)) := by
      rw [dT_eq, dist_eq_norm]; rfl
    rw [e]; exact hx
  · show qT (ellT S.L S.mT) (WalkBridge.lift S x) ∈ S.Ω ((q.1 : ℕ) + 2)
    rwa [qT_lift]

/-- `L^{j+1}a₀ ≤ s_j = M_wa_j`. -/
lemma pow_succ_a0_le (j : ℕ) (hM : 12 ≤ S.L ^ S.mM) :
    (S.L : ℝ) ^ (j + 1) * SequenceAverages.a0 S ≤ sM S j := by
  have hmM : S.mM ≠ 0 := by
    intro h0; rw [h0, pow_zero] at hM; omega
  have hML : (S.L : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.le_self_pow hmM S.L
  have hsp : sM S j = ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ j * SequenceAverages.a0 S) := rfl
  rw [hsp, pow_succ, mul_comm ((S.L : ℝ) ^ j) (S.L : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_right hML (by have := SequenceAverages.a0_pos S; positivity)

/-- **The facts at a point of `𝐁` in `□̃⁴`**: its scale is at most `j + 1`; the sites within `L^{j(y)}` of it lie in `□̃⁹`;
and so do the blocks of the level `j(y)` at it and at its neighbour in the direction `0`. -/
lemma near_facts (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq) (hy4 : y ∈ enl q 4) :
    S.toDomSeq.sc y ≤ (q.1 : ℕ) + 1 ∧
      (∀ z, Blocks.dinf z y ≤ S.L ^ S.toDomSeq.sc y → z ∈ enl q 9) ∧
      RetainedUnit.blockN S (S.toDomSeq.sc y) (crd S (S.toDomSeq.sc y) (S.ef y)) ⊆ enl q 9 ∧
      RetainedUnit.blockN S (S.toDomSeq.sc y) (crd S (S.toDomSeq.sc y) (S.ef y) + unit _ 0) ⊆ enl q 9 := by
  have hs := sM_pos (S := S) q.1
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hyc : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 5 * sM S q.1 := by
    have : dist (S.ef y) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy4
    push_cast at this; linarith
  have hsc : S.toDomSeq.sc y ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hLn : (S.L : ℝ) ^ S.toDomSeq.sc y * SequenceAverages.a0 S ≤ sM S q.1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hsc) ha0.le).trans (pow_succ_a0_le q.1 hM)
  have hin9 : ∀ z, dist (S.ef z) (S.ef y) ≤ 2 * sM S q.1 → z ∈ enl q 9 := fun z hz => by
    show dist (S.ef z) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    have := dist_triangle (S.ef z) (S.ef y) (cubeC hM hR (q := q))
    push_cast; linarith
  obtain ⟨-, hjk, hTL, -⟩ := SFBounds.detB_facts S hy
  have hlp : RetainedGauge.levelPoint S (S.toDomSeq.sc y) (crd S (S.toDomSeq.sc y) (S.ef y)) = S.ef y :=
    RetainedGauge.levelPoint_crd S hjk hTL
  have hsp : sp S.L S.k (S.toDomSeq.sc y) = (S.L : ℝ) ^ S.toDomSeq.sc y * SequenceAverages.a0 S := rfl
  refine ⟨hsc, fun z hz => hin9 z ?_, fun x hx => hin9 x ?_, fun x hx => hin9 x ?_⟩
  · rw [dist_eq_norm]
    show ‖emb S.L S.k S.mT z - emb S.L S.k S.mT y‖ ≤ _
    rw [norm_emb_sub S.Lpos (N0_eq S)]
    have : (Blocks.dinf z y : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y := by exact_mod_cast hz
    have h1 : (Blocks.dinf z y : ℝ) * eta S.L S.k ≤ (S.L : ℝ) ^ S.toDomSeq.sc y * SequenceAverages.a0 S :=
      mul_le_mul_of_nonneg_right this (eta_pos S.Lpos).le
    linarith
  · have h1 : dist (S.ef x) (RetainedGauge.levelPoint S (S.toDomSeq.sc y) (crd S (S.toDomSeq.sc y) (S.ef y))) ≤
        sp S.L S.k (S.toDomSeq.sc y) / 2 := hx
    rw [hlp, hsp] at h1
    linarith
  · have h1 : dist (S.ef x) (RetainedGauge.levelPoint S (S.toDomSeq.sc y)
        (crd S (S.toDomSeq.sc y) (S.ef y) + unit _ 0)) ≤ sp S.L S.k (S.toDomSeq.sc y) / 2 := hx
    have hofs : crd S (S.toDomSeq.sc y) (S.ef y) + unit _ 0 =
        LatticePaths.ofs (crd S (S.toDomSeq.sc y) (S.ef y)) (Pi.single 0 1) := by
      have := LatticePaths.ofs_add_single (crd S (S.toDomSeq.sc y) (S.ef y)) 0 0 1
      rw [zero_add, LatticePaths.ofs_zero, one_smul] at this
      exact this.symm
    rw [hofs, RetainedGauge.levelPoint_ofs S hjk, hlp] at h1
    have h2 : ‖(fun ν => ((((Pi.single 0 1 : Fin 4 → ℤ) ν : ℤ) : ℝ) * sp S.L S.k (S.toDomSeq.sc y) :
        AddCircle (ellT S.L S.mT)))‖ ≤ sp S.L S.k (S.toDomSeq.sc y) := by
      refine (pi_norm_le_iff_of_nonneg (Lattices.sp_pos S.Lpos _).le).2 fun ν => ?_
      refine (Lattices.norm_coe_le _).trans ?_
      have hsp0 : 0 < sp S.L S.k (S.toDomSeq.sc y) := Lattices.sp_pos S.Lpos (S.toDomSeq.sc y)
      by_cases hν : ν = 0
      · subst hν; simp [abs_of_pos hsp0]
      · simp [Pi.single_eq_of_ne hν, hsp0.le]
    have h3 := dist_triangle (S.ef x) (S.ef y + fun ν => ((((Pi.single 0 1 : Fin 4 → ℤ) ν : ℤ) : ℝ) *
      sp S.L S.k (S.toDomSeq.sc y) : AddCircle (ellT S.L S.mT))) (S.ef y)
    have h4 : dist (S.ef y + fun ν => ((((Pi.single 0 1 : Fin 4 → ℤ) ν : ℤ) : ℝ) *
        sp S.L S.k (S.toDomSeq.sc y) : AddCircle (ellT S.L S.mT))) (S.ef y) ≤ sp S.L S.k (S.toDomSeq.sc y) := by
      rw [dist_eq_norm, add_sub_cancel_left]; exact h2
    rw [hsp] at h1 h3 h4
    linarith

/-! ### The value of `Q'` at a point of `𝐁` -/

/-- `(Q'g)(y) = avgW_{W_𝐔}(y)g` at a point `y` of `𝐁`. -/
lemma Qd_val (U : Config N (SequenceAverages.N0 S)) (g : Site (SequenceAverages.N0 S) → Mat)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq) :
    Qd S U g y = SmallFieldDecay.avgW S.toDomSeq (SFBounds.Wf S U) y g := by
  show SFBounds.extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U g) y = _
  refine (dif_pos hy).trans ((SFBounds.Qpseq_eq S U g (SFBounds.toBP S y hy)).trans ?_)
  rw [SFBounds.ptOfBP_toBP S y hy]

/-- `Q'g` vanishes at the sites outside `𝐁`. -/
lemma Qd_off (U : Config N (SequenceAverages.N0 S)) (g : Site (SequenceAverages.N0 S) → Mat)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∉ SmallFieldBlocks.detB S.toDomSeq) : Qd S U g y = 0 :=
  dif_neg hy

/-- **`Q'(h²_□g)` vanishes at the points of `𝐁` outside `□̃⁴`**, at every configuration. -/
lemma Qd_h2_far (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (U : Config N (SequenceAverages.N0 S)) (g : Site (SequenceAverages.N0 S) → Mat)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq) (hy4 : y ∉ enl q 4) :
    Qd S U (hmul (h2D hD q) g) y = 0 := by
  rw [Qd_val U _ hy, SmallFieldDecay.avgW_blk S.toDomSeq _ hy]
  refine (congrArg _ (Finset.sum_eq_zero fun x hx => ?_)).trans (smul_zero _)
  have h0 := (hWDir_zero_blk_far hD hq ⟨y, hy⟩ hy4 hx 0).1
  simp [hmul, h2D, h0, Ad]

/-- **The transports of a block read the configuration on the block only**: if the sites within `L^{j(y)}` of `y` lie in
`X` and `U = U'` on the bonds of `X`, then `W_U(y, x) = W_{U'}(y, x)`. -/
lemma Wf_congr_near [NeZero N] (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {X : Set (Site (SequenceAverages.N0 S))} {U U' : Config N (SequenceAverages.N0 S)}
    (hUU : ∀ μ x, x ∈ X → x + unit _ μ ∈ X → U μ x = U' μ x) {y : Site (SequenceAverages.N0 S)}
    (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq) (hX : ∀ z, Blocks.dinf z y ≤ S.L ^ S.toDomSeq.sc y → z ∈ X)
    (x : Site (SequenceAverages.N0 S)) : SFBounds.Wf S U y x = SFBounds.Wf S U' y x := by
  obtain ⟨hlat, hjk, -⟩ := SFBounds.detB_facts S hy
  have he : ∀ V : Config N (SequenceAverages.N0 S), SFBounds.Wf S V y x =
      SFBounds.Wlev S V (S.toDomSeq.sc y) y hlat x := fun V => dif_pos hlat
  rw [he, he]
  exact RelativeAverage.retainedAverageTransport_congr_on_block (hS S) S.mT S.k _ hjk (SFBounds.c0Of S hlat) hnn U U'
    (fun i z hz hz' => hUU i z (hX z (WalkLocalTransports.dinf_of_mem_block S hlat hz))
      (hX _ (WalkLocalTransports.dinf_of_mem_block S hlat hz'))) _

/-- The bonds of a moved configuration are analytic in the move: `v ↦ e^{ia₀v₁(b)}U(b)`. -/
lemma move_val_analyticAt (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) (μ : Fin 4) (z : Site (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun v' => (((Quad.move U v').U μ z : GLN) : Mat)) v := by
  have hlin : AnalyticAt ℂ (fun v' : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
        Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1) μ z)) v := by
    have h0 : AnalyticAt ℂ (fun v' : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) => v'.1 μ z) v :=
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) z).comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) μ).comp
          (ContinuousLinearMap.fst ℂ _ _))).analyticAt v
    exact (h0.const_smul (c := ((SequenceAverages.a0 S : ℝ) : ℂ))).const_smul (c := Complex.I)
  have e : ∀ v' : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S), (((Quad.move U v').U μ z : GLN) : Mat) =
        NormedSpace.exp (Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1) μ z)) * ((U μ z : GLN) : Mat) :=
    fun v' => by
      show ((expU (Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ) • v'.1) μ z)) * U μ z : GLN) : Mat) = _
      rw [Units.val_mul, expU_val]
  simp only [e]
  exact ((NormedSpace.exp_analytic _).comp hlin).mul analyticAt_const

/-! ### The local factor `Q'h²_□` -/

section QpFactor

variable [NeZero N] (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR)

/-- **(W1), reading**: `Q'h²_□f` depends on `f` on `□̃⁴` only. -/
lemma Qpfac_reads (U : Config N (SequenceAverages.N0 S)) (f : Site (SequenceAverages.N0 S) → Mat) :
    (Qd S U * hmulL (h2D hD q) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) f =
      (Qd S U * hmulL (h2D hD q) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
        (fun x => if x ∈ enl q 4 then f x else 0) := by
  show Qd S U (hmulL (h2D hD q) f) = Qd S U (hmulL (h2D hD q) (fun x => if x ∈ enl q 4 then f x else 0))
  congr 1
  funext x
  show (((h2D hD q x : ℝ)) : ℂ) • f x = (((h2D hD q x : ℝ)) : ℂ) • (if x ∈ enl q 4 then f x else 0)
  split_ifs with hx
  · rfl
  · simp [h2D, hWDir_zero_of_not_mem hD hx]

/-- **(W1), bound**: `‖Q'(h²_□f)(y)‖ ≤ 2a₀L^{j(y)}N_y(f)` where the transports of the block of `y` at most double the
norms: `Q'` is a mean of transported values over the block (`avgW_norm_le`), and `|h²_□f| ≤ |f| ≤ a₀a_yN_y(f)`. -/
lemma Qpfac_bound (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (f : Site (SequenceAverages.N0 S) → Mat)
    (y : WalkLocal.Bp S) (hW : ∀ x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, ∀ Z : Mat,
      ‖Ad (SFBounds.Wf S U y.1 x) Z‖ ≤ 2 * ‖Z‖) :
    ‖Qd S U (hmul (h2D hD q) f) y.1‖ ≤
      2 * WalkLocal.vectorBlockSpacing S y.1 * WalkLocal.retainedBlockNorm U β (.field 1) (fun _ => f) y := by
  rw [Qd_val U _ y.2]
  refine (avgW_norm_le S (SFBounds.Wf S U) y hW _).trans ?_
  have hN := field_nonneg U β (fun _ : Fin 1 => f) y
  have ha0 := SequenceAverages.a0_pos S
  have haB : 0 < SequenceAverages.a0 S * WalkLocal.aB S y := mul_pos ha0 (pow_pos (by exact_mod_cast S.Lpos) _)
  have hvb : WalkLocal.vectorBlockSpacing S y.1 = SequenceAverages.a0 S * WalkLocal.aB S y := rfl
  have hC : nrmB S (hmul (h2D hD q) f) y ≤
      WalkLocal.vectorBlockSpacing S y.1 * WalkLocal.retainedBlockNorm U β (.field 1) (fun _ => f) y := by
    rw [hvb]
    refine nrmB_le_of (mul_nonneg haB.le hN) fun x hx => ?_
    have hb := blk_field_le U β (fun _ : Fin 1 => f) y hx
    have h1 : ‖f x‖ ≤ ‖fun _ : Fin 1 => f x‖ := norm_le_pi_norm (fun _ : Fin 1 => f x) 0
    have h2 := norm_nonneg (fun j : Fin 1 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) U j.2 f x)
    have h3 : (SequenceAverages.a0 S * WalkLocal.aB S y)⁻¹ * ‖fun _ : Fin 1 => f x‖ ≤
        WalkLocal.retainedBlockNorm U β (.field 1) (fun _ => f) y := by linarith
    rw [inv_mul_le_iff₀ haB] at h3
    have hh := (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
    have hh1 : h2D hD q x ≤ 1 := pow_le_one₀ hh.1 hh.2
    have hh0 : 0 ≤ h2D hD q x := by unfold h2D; positivity
    calc ‖hmul (h2D hD q) f x‖ = h2D hD q x * ‖f x‖ := by
          simp only [hmul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh0]
      _ ≤ 1 * ‖f x‖ := mul_le_mul_of_nonneg_right hh1 (norm_nonneg _)
      _ ≤ _ := by linarith
  linarith

/-- **(W2), locality**: `Q'h²_□` depends on the configuration on the bonds of `□̃⁹` only. -/
lemma Qpfac_loc (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 9 → x + unit _ μ ∈ enl q 9 → U μ x = U' μ x) :
    Qd S U * hmulL (h2D hD q) = Qd S U' * hmulL (h2D hD q) := by
  refine LinearMap.ext fun f => ?_
  funext y
  show Qd S U (hmul (h2D hD q) f) y = Qd S U' (hmul (h2D hD q) f) y
  by_cases hy : y ∈ SmallFieldBlocks.detB S.toDomSeq
  · by_cases hy4 : y ∈ enl q 4
    · rw [Qd_val U _ hy, Qd_val U' _ hy]
      simp only [SmallFieldDecay.avgW, Wf_congr_near hnn hUU hy (near_facts hD hq hy hy4).2.1]
    · rw [Qd_h2_far hD hq U f hy hy4, Qd_h2_far hD hq U' f hy hy4]
  · rw [Qd_off U _ hy, Qd_off U' _ hy]

/-- **(W2), holomorphy**: `v ↦ Q'(𝐔(v))h²_□`, `𝐔(v) = e^{ia₀v₁}U`, is holomorphic at a `v` at which the cone conditions
hold at the points of `𝐁` in `□̃⁴` (`Qpseq_analyticAt_cone`); at the other points the factor vanishes. -/
lemma Qpfac_holo (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (U : Config N (SequenceAverages.N0 S))
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S))
    (hQG : ∀ y (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq), y ∈ enl q 4 →
      SFCov.QGood1 (hS S) S.mT S.k (Quad.move U v).U (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y))) :
    AnalyticAt ℂ (fun v' => LinearMap.toContinuousLinearMap (Qd S (Quad.move U v').U * hmulL (h2D hD q))) v := by
  refine WalkLocal.triple_linear_family_analyticAt fun f => ?_
  refine AnalyticAt.pi fun y => ?_
  show AnalyticAt ℂ (fun v' => Qd S (Quad.move U v').U (hmul (h2D hD q) f) y) v
  by_cases hy : y ∈ SmallFieldBlocks.detB S.toDomSeq
  · by_cases hy4 : y ∈ enl q 4
    · have e : ∀ v', Qd S (Quad.move U v').U (hmul (h2D hD q) f) y =
          Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (Quad.move U v').U (hmul (h2D hD q) f)
            (SFBounds.toBP S y hy) := fun v' => dif_pos hy
      simp only [e]
      exact SFCov.Qpseq_analyticAt_cone S (fun v' => (Quad.move U v').U) (move_val_analyticAt U v)
        (fun l _ => hnn l) (fun _ => hmul (h2D hD q) f) (fun _ => analyticAt_const) _ 0 (hQG y hy hy4)
    · have e : ∀ v', Qd S (Quad.move U v').U (hmul (h2D hD q) f) y = 0 := fun v' => Qd_h2_far hD hq _ f hy hy4
      simp only [e]
      exact analyticAt_const
  · have e : ∀ v', Qd S (Quad.move U v').U (hmul (h2D hD q) f) y = 0 := fun v' => Qd_off _ _ hy
    simp only [e]
    exact analyticAt_const

/-- **(W2), covariance**: `Q'(𝐔^u)h²_□(Ad_uf) = Ad_uQ'(𝐔)h²_□f` where the cone conditions hold at `𝐔` and at `𝐔^u` at the
points of `𝐁` in `□̃⁴` (`Qpseq_gauge_chart`, no bound on `u`); at the other points both sides vanish. -/
lemma Qpfac_cov (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (U : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN)
    (hQG : ∀ y (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq), y ∈ enl q 4 →
      SFCov.QGood1 (hS S) S.mT S.k U (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y)))
    (hQG' : ∀ y (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq), y ∈ enl q 4 →
      SFCov.QGood1 (hS S) S.mT S.k (U.gauge u) (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y)))
    (f : Site (SequenceAverages.N0 S) → Mat) :
    (Qd S (U.gauge u) * hmulL (h2D hD q) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
        (fun x => Ad (u x) (f x)) =
      fun x => Ad (u x) ((Qd S U * hmulL (h2D hD q) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) f x) := by
  funext y
  show Qd S (U.gauge u) (hmul (h2D hD q) (fun x => Ad (u x) (f x))) y = Ad (u y) (Qd S U (hmul (h2D hD q) f) y)
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => le_trans (by omega) (hnn l)
  by_cases hy : y ∈ SmallFieldBlocks.detB S.toDomSeq
  · by_cases hy4 : y ∈ enl q 4
    · have e : hmul (h2D hD q) (fun x => Ad (u x) (f x)) = fun x => Ad (u x) (hmul (h2D hD q) f x) := by
        funext x
        show (((h2D hD q x : ℝ)) : ℂ) • Ad (u x) (f x) = Ad (u x) ((((h2D hD q x : ℝ)) : ℂ) • f x)
        rw [Ad_smul]
      obtain ⟨hlat, hjk, -⟩ := SFBounds.detB_facts S hy
      have hu : SFCov.uB S u (SFBounds.toBP S y hy) = u y := by
        show u (SFCov.ups _ _ _ _ (crd S (S.toDomSeq.sc y) (S.ef y))) = u y
        rw [BlockFormDirichlet.LayerBump.ups_crd_ef S hjk hlat]
      rw [e]
      show SFBounds.extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) (U.gauge u)
          (fun x => Ad (u x) (hmul (h2D hD q) f x))) y =
        Ad (u y) (SFBounds.extB S (Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U (hmul (h2D hD q) f)) y)
      rw [SFBounds.extB, SFBounds.extB, dif_pos hy, dif_pos hy,
        SFCov.Qpseq_gauge_chart S U u _ _ (SFCov.QChart_of_QGood1 _ _ _ hn2 U _ _ _ (hQG y hy hy4))
          (SFCov.QChart_of_QGood1 _ _ _ hn2 (U.gauge u) _ _ _ (hQG' y hy hy4)), hu]
    · rw [Qd_h2_far hD hq _ _ hy hy4, Qd_h2_far hD hq _ _ hy hy4]
      simp [Ad]
  · rw [Qd_off _ _ hy, Qd_off _ _ hy]
    simp [Ad]

end QpFactor

/-- `Φ ∈ 𝔔_u(□)` for a quadruple admissible on `□̃⁹`. -/
lemma qsmall_of_adm {hD : GridDirichlet S hM hR ΩD} {RW : ℕ} {G : GaugeGroup N} {ccube : ℝ}
    {q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}} {Φ : Quad S N}
    (hΦ : Admissible hD RW (Qu (hM := hM) (hR := hR) G ccube) (enl q.1 9) Φ) : Φ ∈ QSmall G ccube 9 q.1 := by
  have h := hΦ q.1 0 q.2 (Nat.zero_le _) subset_rfl
  unfold Qu at h
  rw [if_pos rfl] at h
  exact h

/-- **The family `Q'h²_□`** (`lem:local-units`(ii), third factor): with the walks `(□)`, on `𝔔_u`, a family of walk
terms from fields to data with the constants `(2, 1, δ)` for every `δ ≥ 0`, given at the quadruples of `𝔔_u(□)` the
doubling of the transports of the blocks of the points of `𝐁` in `□̃⁴` and the cone conditions there
(`Wf_double_small`, `qgood1_small`, `near_facts`). -/
theorem Qpfac_family [NeZero N] (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) {G : GaugeGroup N} {ccube : ℝ} (β : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)])
    (hD2 : ∀ (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (Φ : Quad S N),
      Φ ∈ QSmall G ccube 9 q.1 → ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, y ∈ enl q.1 4 → ∀ x (Z : Mat),
        ‖Ad (SFBounds.Wf S Φ.U y x) Z‖ ≤ 2 * ‖Z‖)
    (hQG : ∀ (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (Φ : Quad S N),
      Φ ∈ QSmall G ccube 9 q.1 → ∀ y (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq), y ∈ enl q.1 4 →
        SFCov.QGood1 (hS S) S.mT S.k Φ.U (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y))) :
    IsWalkFamily G (fieldKind β) pointDataKind (Qu (hM := hM) (hR := hR) G ccube) 2 1 δ ω (fun _ => 2)
      (fun q Φ => LinearMap.toContinuousLinearMap (Qd S Φ.U * hmulL (h2D hD q.1))) := by
  refine oneCube_family_self (fieldKind β) pointDataKind _ Subtype.val Subtype.val_injective ω hω _ (by norm_num) 1
    hδ (fun U f y => field_nonneg U β _ y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ hΦ f y hy => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v hΦ => ?_) (fun q Φ u _ hΦ hΦ' f => ?_)
  · exact Qpfac_reads hD q.1 Φ.U f
  · show ‖Qd S Φ.U (hmul (h2D hD q.1) f) y.1‖ = 0
    rw [Qd_h2_far hD q.2 Φ.U f y.2 hy, norm_zero]
  · rw [zpow_one]
    exact Qpfac_bound hD q.1 Φ.U β f y fun x _ Z => hD2 q Φ (qsmall_of_adm hΦ) y.1 y.2 hy x Z
  · show LinearMap.toContinuousLinearMap (Qd S Φ.U * hmulL (h2D hD q.1)) =
      LinearMap.toContinuousLinearMap (Qd S Φ'.U * hmulL (h2D hD q.1))
    rw [Qpfac_loc hD q.1 q.2 hnn Φ.U Φ'.U fun μ x hx hx' => (hEq.2.1 μ x hx hx').1]
  · exact Qpfac_holo hD q.1 q.2 hnn U v fun y hy hy4 => hQG q _ (qsmall_of_adm hΦ) y hy hy4
  · exact Qpfac_cov hD q.1 q.2 hnn Φ.U u (fun y hy hy4 => hQG q Φ (qsmall_of_adm hΦ) y hy hy4)
      (fun y hy hy4 => hQG q (Φ.gauge u) (qsmall_of_adm hΦ') y hy hy4) f

/-! ### The transports of a block through `Q'`, and the local factor `Q'^*h²_□` -/

section Transports

variable [NeZero N]

/-- `(Q'^*g)(x) = Ad_{W(bc x, x)}^{-1}g(bc x)`. -/
lemma Qsd_val (U : Config N (SequenceAverages.N0 S)) (g : Site (SequenceAverages.N0 S) → Mat)
    (x : Site (SequenceAverages.N0 S)) :
    Qsd S U g x = Ad (SFBounds.Wf S U (SmallFieldBlocks.bc S.toDomSeq x) x)⁻¹ (g (SmallFieldBlocks.bc S.toDomSeq x)) := by
  show QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (SFBounds.RpL S g) x = _
  rw [SFBounds.QpseqStar_eq S U]
  show Ad (SFBounds.Wf S U (SmallFieldBlocks.bc S.toDomSeq x) x)⁻¹
      (SFBounds.extB S (SFBounds.RpL S g) (SmallFieldBlocks.bc S.toDomSeq x)) = _
  rw [WalkLocal.extB_RpL S g, if_pos (SFBounds.bc_mem_detB S x)]

/-- **A transport of a block through `Q'`**: `Ad_{W(y,x)}Z = L^{4j(y)}(Q'(Z1_x))(y)` for `x` in the block of `y`. -/
lemma Ad_Wf_probe (U : Config N (SequenceAverages.N0 S)) {y : Site (SequenceAverages.N0 S)}
    (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y) y) (Z : Mat) :
    Ad (SFBounds.Wf S U y x) Z = ((((S.L : ℝ) ^ (4 * S.toDomSeq.sc y) : ℝ) : ℂ)) •
      Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U (Pi.single x Z) (SFBounds.toBP S y hy) := by
  have hc : ((((S.L : ℝ) ^ (4 * S.toDomSeq.sc y) : ℝ) : ℂ)) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (pow_pos (by exact_mod_cast S.Lpos) _).ne'
  have hDL : ((S.toDomSeq.L : ℕ) : ℝ) = (S.L : ℝ) := rfl
  rw [SFBounds.Qpseq_eq S U _ _, SFBounds.ptOfBP_toBP S y hy, SmallFieldDecay.avgW_blk S.toDomSeq _ hy,
    Finset.sum_eq_single x (fun x' _ hne => by rw [Pi.single_eq_of_ne hne]; simp [Ad]) (fun hn => absurd hx hn),
    Pi.single_eq_same, smul_smul, hDL, mul_inv_cancel₀ hc, one_smul]

/-- `uB(u)` at the point of `𝐁` of a site of `𝐁` is `u` there. -/
lemma uB_toBP (u : Site (SequenceAverages.N0 S) → GLN) {y : Site (SequenceAverages.N0 S)}
    (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq) : SFCov.uB S u (SFBounds.toBP S y hy) = u y := by
  obtain ⟨hlat, hjk, -⟩ := SFBounds.detB_facts S hy
  show u (SFCov.ups _ _ _ _ (crd S (S.toDomSeq.sc y) (S.ef y))) = u y
  rw [BlockFormDirichlet.LayerBump.ups_crd_ef S hjk hlat]

/-- **The covariance of a transport of a block** between two configurations in the charts:
`Ad_{W_{U^u}(y,x)}Ad_{u(x)} = Ad_{u(y)}Ad_{W_U(y,x)}`. -/
lemma Ad_Wf_gauge (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y) y)
    (hQ : SFCov.QChart (hS S) S.mT S.k U (S.toDomSeq.sc y) (crd S (S.toDomSeq.sc y) (S.ef y)))
    (hQ' : SFCov.QChart (hS S) S.mT S.k (U.gauge u) (S.toDomSeq.sc y) (crd S (S.toDomSeq.sc y) (S.ef y)))
    (Z : Mat) : Ad (SFBounds.Wf S (U.gauge u) y x) (Ad (u x) Z) = Ad (u y) (Ad (SFBounds.Wf S U y x) Z) := by
  rw [Ad_Wf_probe _ hy hx, Ad_Wf_probe _ hy hx]
  have e : (Pi.single x (Ad (u x) Z) : Site (SequenceAverages.N0 S) → Mat) =
      fun z => Ad (u z) ((Pi.single x Z : Site (SequenceAverages.N0 S) → Mat) z) := by
    funext z
    by_cases hz : z = x
    · subst hz; simp
    · simp [Pi.single_eq_of_ne hz, Ad]
  rw [e, SFCov.Qpseq_gauge_chart S U u _ _ hQ hQ', uB_toBP u hy, Ad_smul]

/-- **The covariance of an inverse transport of a block** between two configurations in the charts. -/
lemma Ad_Wf_inv_gauge (U : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y) y)
    (hQ : SFCov.QChart (hS S) S.mT S.k U (S.toDomSeq.sc y) (crd S (S.toDomSeq.sc y) (S.ef y)))
    (hQ' : SFCov.QChart (hS S) S.mT S.k (U.gauge u) (S.toDomSeq.sc y) (crd S (S.toDomSeq.sc y) (S.ef y)))
    (Z' : Mat) :
    Ad (SFBounds.Wf S (U.gauge u) y x)⁻¹ (Ad (u y) Z') = Ad (u x) (Ad (SFBounds.Wf S U y x)⁻¹ Z') := by
  have h1 : Ad (SFBounds.Wf S U y x) (Ad (SFBounds.Wf S U y x)⁻¹ Z') = Z' := by
    rw [← Ad_mul, mul_inv_cancel, Ad_one]
  have h2 := Ad_Wf_gauge U u hy hx hQ hQ' (Ad (SFBounds.Wf S U y x)⁻¹ Z')
  rw [h1] at h2
  rw [← h2, Ad_inv_Ad]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A transport of a block is analytic along the cone condition** (through `Q'`, `Qpseq_analyticAt_cone`). -/
lemma Ad_Wf_analyticAt (U : E → Config N (SequenceAverages.N0 S)) {p₀ : E}
    (hU : ∀ μ z, AnalyticAt ℂ (fun p => ((U p μ z : GLN) : Mat)) p₀)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y) y)
    (hQ : SFCov.QGood1 (hS S) S.mT S.k (U p₀) (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y))) (Z : Mat) :
    AnalyticAt ℂ (fun p => Ad (SFBounds.Wf S (U p) y x) Z) p₀ := by
  simp only [Ad_Wf_probe _ hy hx Z]
  exact (SFCov.Qpseq_analyticAt_cone S U hU (fun l _ => hnn l) (fun _ => Pi.single x Z) (fun _ => analyticAt_const)
    (SFBounds.toBP S y hy) 0 hQ).const_smul (c := ((((S.L : ℝ) ^ (4 * S.toDomSeq.sc y) : ℝ) : ℂ)))

/-- **The inverse of an analytic family of adjoint actions is analytic**: if `p ↦ Ad_{W(p)}Z` is analytic for every `Z`,
so is `p ↦ Ad_{W(p)⁻¹}Z'` (the inverse of the linear map `Ad_{W(p)}`, `analyticAt_inverse`). -/
lemma Ad_inv_analyticAt {W : E → GLN} {p₀ : E} (hW : ∀ Z : Mat, AnalyticAt ℂ (fun p => Ad (W p) Z) p₀) (Z' : Mat) :
    AnalyticAt ℂ (fun p => Ad (W p)⁻¹ Z') p₀ := by
  have hA : AnalyticAt ℂ (fun p => RelativeAverage.AdL (W p)) p₀ :=
    WalkLocal.triple_linear_family_analyticAt (F := fun p => (RelativeAverage.AdL (W p)).toLinearMap) hW
  have h1 : ∀ g : GLN, RelativeAverage.AdL g * RelativeAverage.AdL g⁻¹ = 1 := fun g =>
    ContinuousLinearMap.ext fun X => show Ad g (Ad g⁻¹ X) = X by rw [← Ad_mul, mul_inv_cancel, Ad_one]
  have h2 : ∀ g : GLN, RelativeAverage.AdL g⁻¹ * RelativeAverage.AdL g = 1 := fun g =>
    ContinuousLinearMap.ext fun X => show Ad g⁻¹ (Ad g X) = X from Ad_inv_Ad g X
  let unit : GLN → (Mat →L[ℂ] Mat)ˣ := fun g => ⟨RelativeAverage.AdL g, RelativeAverage.AdL g⁻¹, h1 g, h2 g⟩
  have hinv : ∀ p, Ring.inverse (RelativeAverage.AdL (W p)) = RelativeAverage.AdL (W p)⁻¹ := fun p =>
    Ring.inverse_unit (unit (W p))
  have hB : AnalyticAt ℂ (fun p => Ring.inverse (RelativeAverage.AdL (W p))) p₀ :=
    (analyticAt_inverse (𝕜 := ℂ) (A := Mat →L[ℂ] Mat) (unit (W p₀))).comp_of_eq hA rfl
  simp only [hinv] at hB
  exact ((ContinuousLinearMap.apply ℂ Mat Z').analyticAt _).comp hB

end Transports

section QpsFactor

variable [NeZero N] (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR)

/-- A site at which `h_□` does not vanish has its block centre in `□̃⁴` when it is a point of `𝐁`. -/
lemma mem_enl4_of_hWDir {y : Site (SequenceAverages.N0 S)} (h0 : hWDir S hM hR hD q y ≠ 0) : y ∈ enl q 4 := by
  by_contra hy
  exact h0 (hWDir_zero_of_not_mem hD hy)

/-- **(W1), reading**: `Q'^*h²_□μ` depends on `μ` on `□̃⁴` only. -/
lemma Qpsfac_reads (U : Config N (SequenceAverages.N0 S)) (f : Site (SequenceAverages.N0 S) → Mat) :
    (Qsd S U * hmulL (h2D hD q) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) f =
      (Qsd S U * hmulL (h2D hD q) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
        (fun x => if x ∈ enl q 4 then f x else 0) := by
  show Qsd S U (hmulL (h2D hD q) f) = Qsd S U (hmulL (h2D hD q) (fun x => if x ∈ enl q 4 then f x else 0))
  congr 1
  funext x
  show (((h2D hD q x : ℝ)) : ℂ) • f x = (((h2D hD q x : ℝ)) : ℂ) • (if x ∈ enl q 4 then f x else 0)
  split_ifs with hx
  · rfl
  · simp [h2D, hWDir_zero_of_not_mem hD hx]

/-- **(W2), locality**: `Q'^*h²_□` depends on the configuration on the bonds of `□̃⁹` only. -/
lemma Qpsfac_loc (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) (U U' : Config N (SequenceAverages.N0 S))
    (hUU : ∀ μ x, x ∈ enl q 9 → x + unit _ μ ∈ enl q 9 → U μ x = U' μ x) :
    Qsd S U * hmulL (h2D hD q) = Qsd S U' * hmulL (h2D hD q) := by
  refine LinearMap.ext fun f => ?_
  funext x
  show Qsd S U (hmul (h2D hD q) f) x = Qsd S U' (hmul (h2D hD q) f) x
  rw [Qsd_val, Qsd_val]
  set y := SmallFieldBlocks.bc S.toDomSeq x
  by_cases h0 : hWDir S hM hR hD q y = 0
  · have e : hmul (h2D hD q) f y = 0 := by simp [hmul, h2D, h0]
    rw [e]; simp [Ad]
  · have hy := SFBounds.bc_mem_detB S x
    rw [Wf_congr_near hnn hUU hy (near_facts hD hq hy (mem_enl4_of_hWDir hD q h0)).2.1 x]

end QpsFactor

/-- **The family `Q'^*h²_□`** (`lem:local-units`(ii), fifth factor): with the walks `(□)`, on `𝔔_u`, a family of walk
terms from data to sources with the constants `(2, 0, δ)` for every `δ ≥ 0`, given at the quadruples of `𝔔_u(□)` the
doubling of the inverse transports of the blocks of the points of `𝐁` in `□̃⁴` and the cone conditions there:
`(Q'^*h²_□μ)(x) = Ad_{W(y,x)}^{-1}h²_□(y)μ(y)` on the block of `y`. -/
theorem Qpsfac_family [NeZero N] (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) {G : GaugeGroup N} {ccube : ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ) (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)])
    (hD2 : ∀ (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (Φ : Quad S N),
      Φ ∈ QSmall G ccube 9 q.1 → ∀ y ∈ SmallFieldBlocks.detB S.toDomSeq, y ∈ enl q.1 4 → ∀ x (Z : Mat),
        ‖Ad (SFBounds.Wf S Φ.U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hQG : ∀ (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (Φ : Quad S N),
      Φ ∈ QSmall G ccube 9 q.1 → ∀ y (hy : y ∈ SmallFieldBlocks.detB S.toDomSeq), y ∈ enl q.1 4 →
        SFCov.QGood1 (hS S) S.mT S.k Φ.U (S.toDomSeq.sc y) 0 (crd S (S.toDomSeq.sc y) (S.ef y))) :
    IsWalkFamily G pointDataKind sourceKind (Qu (hM := hM) (hR := hR) G ccube) 2 0 δ ω (fun _ => 2)
      (fun q Φ => LinearMap.toContinuousLinearMap (Qsd S Φ.U * hmulL (h2D hD q.1))) := by
  have hn2 : ∀ l, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l := fun l => le_trans (by omega) (hnn l)
  refine oneCube_family_self pointDataKind sourceKind _ Subtype.val Subtype.val_injective ω hω _ (by norm_num) 0
    hδ (fun U f y => norm_nonneg _) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ hΦ f y hy => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v hΦ => ?_) (fun q Φ u _ hΦ hΦ' f => ?_)
  · exact Qpsfac_reads hD q.1 Φ.U f
  · -- vanishing: `h_□(y) = 0` for `y ∉ □̃⁴`
    refine le_antisymm (supSet_le_of _ _ le_rfl fun x hx => ?_) (supSet_nonneg _ _)
    have hbx : SmallFieldBlocks.bc S.toDomSeq x = y.1 := WalkLocal.bc_of_mem_blk S.toDomSeq y.2 (Finset.mem_coe.1 hx)
    have h0 := hWDir_zero_of_not_mem hD hy
    refine (pi_norm_le_iff_of_nonneg le_rfl).2 fun _ => ?_
    show ‖Qsd S Φ.U (hmul (h2D hD q.1) f) x‖ ≤ 0
    rw [Qsd_val, hbx]
    simp [hmul, h2D, h0, Ad]
  · -- the bound by `y` itself
    rw [zpow_zero, mul_one]
    show supSet _ _ ≤ 2 * ‖f y.1‖
    have h2 : (0 : ℝ) ≤ 2 * ‖f y.1‖ := mul_nonneg (by norm_num) (norm_nonneg _)
    refine supSet_le_of _ _ h2 fun x hx => (pi_norm_le_iff_of_nonneg h2).2 fun _ => ?_
    have hbx : SmallFieldBlocks.bc S.toDomSeq x = y.1 := WalkLocal.bc_of_mem_blk S.toDomSeq y.2 (Finset.mem_coe.1 hx)
    show ‖Qsd S Φ.U (hmul (h2D hD q.1) f) x‖ ≤ 2 * ‖f y.1‖
    rw [Qsd_val, hbx]
    refine (hD2 q Φ (qsmall_of_adm hΦ) y.1 y.2 hy x _).trans ?_
    have hh := (toDomainsDirichlet S hM hR hD).pu_mem q.1 (WalkBridge.lift S y.1)
    have hh1 : h2D hD q.1 y.1 ≤ 1 := pow_le_one₀ hh.1 hh.2
    have hh0 : 0 ≤ h2D hD q.1 y.1 := by unfold h2D; positivity
    have : ‖hmul (h2D hD q.1) f y.1‖ ≤ ‖f y.1‖ := by
      simp only [hmul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh0]
      exact (mul_le_mul_of_nonneg_right hh1 (norm_nonneg _)).trans_eq (one_mul _)
    linarith
  · show LinearMap.toContinuousLinearMap (Qsd S Φ.U * hmulL (h2D hD q.1)) =
      LinearMap.toContinuousLinearMap (Qsd S Φ'.U * hmulL (h2D hD q.1))
    rw [Qpsfac_loc hD q.1 q.2 hnn Φ.U Φ'.U fun μ x hx hx' => (hEq.2.1 μ x hx hx').1]
  · -- holomorphy
    refine WalkLocal.triple_linear_family_analyticAt fun f => ?_
    refine AnalyticAt.pi fun x => ?_
    show AnalyticAt ℂ (fun v' => Qsd S (Quad.move U v').U (hmul (h2D hD q.1) f) x) v
    simp only [Qsd_val]
    by_cases h0 : hWDir S hM hR hD q.1 (SmallFieldBlocks.bc S.toDomSeq x) = 0
    · have e : hmul (h2D hD q.1) f (SmallFieldBlocks.bc S.toDomSeq x) = 0 := by simp [hmul, h2D, h0]
      simp only [e, Ad, mul_zero, zero_mul]
      exact analyticAt_const
    · have hy := SFBounds.bc_mem_detB S x
      exact Ad_inv_analyticAt (fun Z => Ad_Wf_analyticAt (fun v' => (Quad.move U v').U) (move_val_analyticAt U v)
        hnn hy (SFBounds.mem_blk_bc S x)
        (hQG q _ (qsmall_of_adm hΦ) _ hy (mem_enl4_of_hWDir hD q.1 h0)) Z) _
  · -- covariance
    funext x
    show Qsd S (Φ.U.gauge u) (hmul (h2D hD q.1) (fun z => Ad (u z) (f z))) x =
      Ad (u x) (Qsd S Φ.U (hmul (h2D hD q.1) f) x)
    rw [Qsd_val, Qsd_val]
    set y := SmallFieldBlocks.bc S.toDomSeq x
    by_cases h0 : hWDir S hM hR hD q.1 y = 0
    · have e1 : hmul (h2D hD q.1) (fun z => Ad (u z) (f z)) y = 0 := by simp [hmul, h2D, h0]
      have e2 : hmul (h2D hD q.1) f y = 0 := by simp [hmul, h2D, h0]
      rw [e1, e2]; simp [Ad]
    · have hy := SFBounds.bc_mem_detB S x
      have hy4 := mem_enl4_of_hWDir hD q.1 h0
      have e : hmul (h2D hD q.1) (fun z => Ad (u z) (f z)) y = Ad (u y) (hmul (h2D hD q.1) f y) := by
        show (((h2D hD q.1 y : ℝ)) : ℂ) • Ad (u y) (f y) = Ad (u y) ((((h2D hD q.1 y : ℝ)) : ℂ) • f y)
        rw [Ad_smul]
      rw [e]
      exact Ad_Wf_inv_gauge Φ.U u hy (SFBounds.mem_blk_bc S x)
        (SFCov.QChart_of_QGood1 _ _ _ hn2 Φ.U _ _ _ (hQG q Φ (qsmall_of_adm hΦ) y hy hy4))
        (SFCov.QChart_of_QGood1 _ _ _ hn2 (Φ.U.gauge u) _ _ _ (hQG q (Φ.gauge u) (qsmall_of_adm hΦ') y hy hy4)) _

/-! ### The geometry of the layer bonds near a cube -/

section LayerGeometry

open BlockFormDirichlet.LayerBump in
/-- **The block centre of a site where `h_□` does not vanish lies in `□̃⁴`** (the first part of `bc_near`). -/
lemma bc_mem_enl4 (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {z : Site (SequenceAverages.N0 S)} (h0 : hWDir S hM hR hD q z ≠ 0) :
    SmallFieldBlocks.bc S.toDomSeq z ∈ enl q 4 := by
  set y' := SmallFieldBlocks.bc S.toDomSeq z with hy'
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have h12 := a0_le_sM (S := S) q.1 hM
  have hzc := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hscz : S.toDomSeq.sc z ≤ (q.1 : ℕ) + 1 :=
    WalkLocal.sc_le_of_near hM hR (inD_of_inDdir S hM hR hD hq) (by linarith)
  have hzb := SFBounds.mem_blk_bc S z
  have hscy' : S.toDomSeq.sc y' = S.toDomSeq.sc z :=
    (SFBounds.sc_of_mem_blk S (SFBounds.bc_mem_detB S z) hzb).symm
  have hd1 := SFBounds.dinf_lt_of_blk S hzb
  have hyz : dist (S.ef y') (S.ef z) < (S.L : ℝ) ^ S.toDomSeq.sc y' * SequenceAverages.a0 S := by
    rw [dist_eq_norm]
    show ‖emb S.L S.k S.mT y' - emb S.L S.k S.mT z‖ < _
    rw [norm_emb_sub S.Lpos (N0_eq S), Blocks.dinf_comm]
    exact mul_lt_mul_of_pos_right hd1 (eta_pos S.Lpos)
  have hp : (S.L : ℝ) ^ S.toDomSeq.sc y' * SequenceAverages.a0 S ≤ sM S q.1 := by
    rw [hscy']
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hscz) ha0.le).trans (pow_succ_a0_le q.1 hM)
  show dist (S.ef y') (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
  have := dist_triangle (S.ef y') (S.ef z) (cubeC hM hR (q := q))
  push_cast
  linarith

/-- The initial site of a layer bond lies in its box. -/
lemma initialFine_mem_Xc (c : SequenceIndex.LBond S) :
    BlockFormDirichlet.LayerBump.initialFine S c ∈
      SFBounds.Xc S c.scale (BlockFormDirichlet.LayerBump.initialFine S c) c.1.2.2 := by
  have hl := BlockFormDirichlet.LayerBump.initialFine_inLat S c
  have h := SFBounds.add_mem_Blk S c.property.1 hl (fun _ => 0) (fun σ => ⟨by simp, by simp⟩)
  have e : (BlockFormDirichlet.LayerBump.initialFine S c + fun σ => (((fun _ : Fin 4 => (0 : ℤ)) σ : ℤ) :
      ZMod (SequenceAverages.N0 S))) = BlockFormDirichlet.LayerBump.initialFine S c := by
    funext σ; simp
  rw [e] at h
  exact Finset.mem_union_left _ h

/-- **The scales at a layer bond**: `j(c₋) ≤ n ≤ j(c₋) + 1`. -/
lemma layer_scale (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (c : SequenceIndex.LBond S) :
    S.toDomSeq.sc (BlockFormDirichlet.LayerBump.initialFine S c) ≤ c.scale ∧
      c.scale ≤ S.toDomSeq.sc (BlockFormDirichlet.LayerBump.initialFine S c) + 1 := by
  refine ⟨?_, SFBounds.Xc_scale S hRM (BlockFormDirichlet.LayerBump.rowIndex_mem S c) (initialFine_mem_Xc c)⟩
  by_contra hn
  push_neg at hn
  have h := (S.toDomSeq.mem_iff (BlockFormDirichlet.LayerBump.initialFine S c) (c.scale + 1)).2 (by omega)
  have hh := S.mem_toDomSeq_Ω.1 h
  rw [BlockFormDirichlet.LayerBump.ef_initialFine S c] at hh
  exact c.property.2.2.2.1 hh

/-- `a_n ≤ s_j` for `n ≤ j + 2` when `M_w ≥ L²`. -/
lemma pow_a0_le_sM {n j : ℕ} (hn : n ≤ j + 2) (hmM : 2 ≤ S.mM) :
    (S.L : ℝ) ^ n * SequenceAverages.a0 S ≤ sM S j := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have hsp : sM S j = ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ j * SequenceAverages.a0 S) := rfl
  have h2 : (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
    push_cast; exact pow_le_pow_right₀ hL1 hmM
  rw [hsp]
  calc (S.L : ℝ) ^ n * SequenceAverages.a0 S ≤ (S.L : ℝ) ^ (j + 2) * SequenceAverages.a0 S :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hn) ha0.le
    _ = (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ j * SequenceAverages.a0 S) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The sites of the box of a layer bond are within `2a_n` of its initial site. -/
lemma dist_Xc_le (c : SequenceIndex.LBond S) {z : Site (SequenceAverages.N0 S)}
    (hz : z ∈ SFBounds.Xc S c.scale (BlockFormDirichlet.LayerBump.initialFine S c) c.1.2.2) :
    dist (S.ef z) (S.ef (BlockFormDirichlet.LayerBump.initialFine S c)) ≤
      2 * ((S.L : ℝ) ^ c.scale * SequenceAverages.a0 S) := by
  have hd := (SFBounds.dinf_Xc S hz).1
  rw [dist_eq_norm]
  show ‖emb S.L S.k S.mT z - emb S.L S.k S.mT _‖ ≤ _
  rw [norm_emb_sub S.Lpos (N0_eq S)]
  have : (Blocks.dinf z (BlockFormDirichlet.LayerBump.initialFine S c) : ℝ) ≤ 2 * (S.L : ℝ) ^ c.scale := by
    exact_mod_cast hd
  have he := eta_pos (k := S.k) S.Lpos
  calc (Blocks.dinf z (BlockFormDirichlet.LayerBump.initialFine S c) : ℝ) * eta S.L S.k
      ≤ 2 * (S.L : ℝ) ^ c.scale * eta S.L S.k := mul_le_mul_of_nonneg_right this he.le
    _ = _ := by ring

/-- The initial site of a layer bond is within `L^{j(y)}a₀` of its initial block centre `y`. -/
lemma dist_initial_center (c : SequenceIndex.LBond S) :
    dist (S.ef (BlockFormDirichlet.LayerBump.initialFine S c)) (S.ef (WalkLocal.layerInitialCenter c).1) <
      (S.L : ℝ) ^ S.toDomSeq.sc (WalkLocal.layerInitialCenter c).1 * SequenceAverages.a0 S := by
  have hzb := SFBounds.mem_blk_bc S (BlockFormDirichlet.LayerBump.initialFine S c)
  have hd1 := SFBounds.dinf_lt_of_blk S hzb
  rw [dist_eq_norm]
  show ‖emb S.L S.k S.mT _ - emb S.L S.k S.mT _‖ < _
  rw [norm_emb_sub S.Lpos (N0_eq S)]
  exact mul_lt_mul_of_pos_right hd1 (eta_pos S.Lpos)

open BlockFormDirichlet.LayerBump in
/-- **A layer bond whose initial block centre lies outside `□̃⁴` sees no site of the support of `h_□`**: `h_□` vanishes at
the first ends of the bonds of its box (such a site has the scale `≤ j + 1`, so the level is `≤ j + 2`, `a_n ≤ s_j`, and
the centre would lie within `4s_j` of the centre of the cube). -/
lemma layer_far (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM) (c : SequenceIndex.LBond S)
    (hy : (WalkLocal.layerInitialCenter c).1 ∉ enl q 4) {b : Site (SequenceAverages.N0 S) × Fin 4}
    (hb : b ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2) : hWDir S hM hR hD q b.1 = 0 := by
  by_contra h0
  have hs := sM_pos (S := S) q.1
  have hzc := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hscz : S.toDomSeq.sc b.1 ≤ (q.1 : ℕ) + 1 := sc_le_of_near hD hq (by linarith)
  have hbX : b.1 ∈ SFBounds.Xc S c.scale (initialFine S c) c.1.2.2 := (Finset.mem_filter.1 hb).2.1
  have hn := SFBounds.Xc_scale S hRM (rowIndex_mem S c) hbX
  have hsc0 := (layer_scale hRM c).1
  have hsy : S.toDomSeq.sc (WalkLocal.layerInitialCenter c).1 = S.toDomSeq.sc (initialFine S c) :=
    SmallFieldBlocks.sc_bc (S := S.toDomSeq) _
  have han := pow_a0_le_sM (S := S) (n := c.scale) (j := q.1) (by omega) hmM
  have hay := pow_a0_le_sM (S := S) (n := S.toDomSeq.sc (WalkLocal.layerInitialCenter c).1) (j := q.1)
    (by omega) hmM
  have hdb := dist_Xc_le c hbX
  have hxy := dist_initial_center c
  apply hy
  show dist (S.ef (WalkLocal.layerInitialCenter c).1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
  have t1 := dist_triangle (S.ef (WalkLocal.layerInitialCenter c).1) (S.ef (initialFine S c)) (cubeC hM hR (q := q))
  have t2 := dist_triangle (S.ef (initialFine S c)) (S.ef b.1) (cubeC hM hR (q := q))
  rw [dist_comm] at hxy
  rw [dist_comm (S.ef (initialFine S c)) (S.ef b.1)] at t2
  push_cast
  linarith

open BlockFormDirichlet.LayerBump in
/-- **A layer bond whose initial block centre lies in `□̃⁴`**: its level is at most `j + 1` (an end in `Ω_n` lies within
`10s_j` of the centre, `sc_le_of_near10`), and the ball of the radius `2a_n` about its initial site lies in `□̃⁹`. -/
lemma layer_near (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hmM : 2 ≤ S.mM) (c : SequenceIndex.LBond S)
    (hy : (WalkLocal.layerInitialCenter c).1 ∈ enl q 4) :
    c.scale ≤ (q.1 : ℕ) + 1 ∧
      ∀ x, dist (S.ef x) (S.ef (initialFine S c)) ≤ 2 * sp S.L S.k c.scale → x ∈ enl q 9 := by
  have hs := sM_pos (S := S) q.1
  have hsy0 := (near_facts hD hq (WalkLocal.layerInitialCenter c).2 hy).1
  have hsy : S.toDomSeq.sc (WalkLocal.layerInitialCenter c).1 = S.toDomSeq.sc (initialFine S c) :=
    SmallFieldBlocks.sc_bc (S := S.toDomSeq) _
  have hsc := layer_scale hRM c
  have han := pow_a0_le_sM (S := S) (n := c.scale) (j := q.1) (by omega) hmM
  have hay := pow_a0_le_sM (S := S) (n := S.toDomSeq.sc (WalkLocal.layerInitialCenter c).1) (j := q.1)
    (by omega) hmM
  have hxy := dist_initial_center c
  have hyc : dist (S.ef (WalkLocal.layerInitialCenter c).1) (cubeC hM hR (q := q)) ≤ 5 * sM S q.1 := by
    have : dist (S.ef (WalkLocal.layerInitialCenter c).1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 :=
      hy
    push_cast at this; linarith
  have hx0c : dist (S.ef (initialFine S c)) (cubeC hM hR (q := q)) < 6 * sM S q.1 := by
    have := dist_triangle (S.ef (initialFine S c)) (S.ef (WalkLocal.layerInitialCenter c).1) (cubeC hM hR (q := q))
    linarith
  have hspn : sp S.L S.k c.scale = (S.L : ℝ) ^ c.scale * SequenceAverages.a0 S := rfl
  refine ⟨?_, fun x hx => ?_⟩
  · rcases c.property.2.2.1 with hp | hp
    · have h1 : c.scale ≤ S.toDomSeq.sc (initialFine S c) :=
        (S.toDomSeq.mem_iff (initialFine S c) c.scale).1
          (S.mem_toDomSeq_Ω.2 (by rw [ef_initialFine]; exact hp))
      omega
    · set x₁ := SFBounds.ynext S c.scale (initialFine S c) c.1.2.2 with hx₁
      have hef : S.ef x₁ = c.1.2.1 + SequenceIndex.step S c.scale c.1.2.2 := by
        rw [hx₁, SFBounds.ef_ynext, ef_initialFine, ← SFBounds.bend_eq_step]; rfl
      have h1 : c.scale ≤ S.toDomSeq.sc x₁ :=
        (S.toDomSeq.mem_iff x₁ c.scale).1 (S.mem_toDomSeq_Ω.2 (by rw [hef]; exact hp))
      have hsp0 : 0 < sp S.L S.k c.scale := Lattices.sp_pos S.Lpos c.scale
      have hd1 : dist (S.ef x₁) (S.ef (initialFine S c)) ≤ sp S.L S.k c.scale := by
        rw [dist_eq_norm, hx₁, SFBounds.ef_ynext, add_sub_cancel_left]
        refine (pi_norm_le_iff_of_nonneg hsp0.le).2 fun ν => ?_
        by_cases hν : ν = c.1.2.2
        · rw [hν]
          simp only [SeqDom.shj, Pi.single_eq_same]
          exact (Lattices.norm_coe_le _).trans (le_of_eq (abs_of_pos hsp0))
        · simp [SeqDom.shj, Pi.single_eq_of_ne hν]
          exact hsp0.le
      have h2 : S.toDomSeq.sc x₁ ≤ (q.1 : ℕ) + 1 := by
        refine sc_le_of_near10 hD hq ?_
        have := dist_triangle (S.ef x₁) (S.ef (initialFine S c)) (cubeC hM hR (q := q))
        linarith
      omega
  · show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((9 : ℕ) : ℝ) + 1) * sM S q.1
    have := dist_triangle (S.ef x) (S.ef (initialFine S c)) (cubeC hM hR (q := q))
    push_cast
    linarith

end LayerGeometry

/-! ### The local factor `Qh²_□` -/

open BlockFormDirichlet.LayerBump in
/-- **`Q(h²_□A)` vanishes at the layer bonds whose initial block centre lies outside `□̃⁴`**, at every configuration
(`Qat_congrB`: the average reads the form on the bonds of the box, where `h_□` vanishes, `layer_far`). -/
lemma Qseq_h2_far [NeZero N] (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hmM : 2 ≤ S.mM) (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) (f : Form1 N (SequenceAverages.N0 S)) (c : SequenceIndex.LBond S)
    (hy : (WalkLocal.layerInitialCenter c).1 ∉ enl q 4) :
    SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) U (HL (h2D hD q) f) c = 0 := by
  rw [qseq_rowIndex S U _ c, SFBounds.Qat_congrB S hnn U (HL (h2D hD q) f) 0 (rowIndex_mem S c) (fun b hb => ?_)]
  · rw [← qseq_rowIndex S U 0 c, map_zero]; rfl
  · show (((h2D hD q b.1 : ℝ)) : ℂ) • f b.2 b.1 = 0
    simp [h2D, layer_far hD hq hRM hmM c hy hb]

open BlockFormDirichlet.LayerBump in
/-- **The family `Qh²_□`** (`lem:local-units`(ii), fourth factor): with the walks `(□)`, on `𝔔_u`, a family of walk
terms from fields (`1`-forms) to data with the constants `(e^{δD₀}·16L², 1, δ)`, `D₀ = 16L + 4`, given at the
quadruples of `𝔔_u(□)` the kernel bound of `lem:average-kernels` and the cone conditions at the layer bonds whose initial
block centre lies in `□̃⁴` (`Qat_small_le`, `qgood1_small`, `layer_near`): `‖(Q(h²A))(c)‖ ≤ 2a_n^{-4}Σ_{b ∈ Bq}‖h²A(b)‖`,
`|Bq| ≤ 8a_n⁴`, and `‖A(b)‖ ≤ a₀a_{y'}N_{y'}(A)` at the block centre `y'` of `b₋`, `a_{y'} ≤ L²a_y`. -/
theorem Qfac_family [NeZero N] (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) {G : GaugeGroup N} {ccube : ℝ} (β : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hnn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (hRM : 18 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hR1 : 1 ≤ S.R * S.L ^ S.mM) (hmM : 2 ≤ S.mM)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)])
    (hQb : ∀ (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (Φ : Quad S N),
      Φ ∈ QSmall G ccube 9 q.1 → ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q.1 4 →
        ∀ A : Form1 N (SequenceAverages.N0 S), ‖SFBounds.Qat S Φ.U A (rowIndex S c)‖ ≤
          2 * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ∑ b ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2, ‖A b.2 b.1‖)
    (hQG : ∀ (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) (Φ : Quad S N),
      Φ ∈ QSmall G ccube 9 q.1 → ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q.1 4 →
        SFCov.QGood1 (hS S) S.mT S.k Φ.U c.1.1 c.1.2.2 (crd S c.1.1 c.1.2.1)) :
    IsWalkFamily G (fieldKind1 β) (dataKind S) (Qu (hM := hM) (hR := hR) G ccube)
      (Real.exp (δ * (16 * S.L + 4)) * (16 * (S.L : ℝ) ^ 2)) 1 δ ω
      (fun _ => Real.exp (δ * (16 * S.L + 4)) * (16 * (S.L : ℝ) ^ 2))
      (fun q Φ => LinearMap.toContinuousLinearMap
        (SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) Φ.U ∘ₗ HL (h2D hD q.1))) := by
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
    linarith
  have hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM := by exact_mod_cast hRM2
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := SequenceAverages.a0_pos S
  have hb0 : (0 : ℝ) ≤ 16 * (S.L : ℝ) ^ 2 := by positivity
  refine oneCube_family_near (fieldKind1 β) (dataKind S) _ Subtype.val Subtype.val_injective ω hω _ hb0 1 hδ
    (fun U f y => field_nonneg U β _ y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ hΦ f y hy M hMb => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v hΦ => ?_) (fun q Φ u _ hΦ hΦ' f => ?_)
  · -- reading
    show SequenceAverages.Qseq S _ _ Φ.U (HL (h2D hD q.1) f) =
      SequenceAverages.Qseq S _ _ Φ.U (HL (h2D hD q.1) (fun μ x => if x ∈ enl q.1 4 then f μ x else 0))
    congr 1
    funext μ x
    show (((h2D hD q.1 x : ℝ)) : ℂ) • f μ x = (((h2D hD q.1 x : ℝ)) : ℂ) • (if x ∈ enl q.1 4 then f μ x else 0)
    split_ifs with hx
    · rfl
    · simp [h2D, hWDir_zero_of_not_mem hD hx]
  · -- vanishing
    refine le_antisymm (Real.sSup_le (fun t ⟨c, hc, ht⟩ => ?_) le_rfl)
      (Real.sSup_nonneg fun t ⟨c, _, ht⟩ => ht ▸ norm_nonneg _)
    rw [ht]
    show ‖SequenceAverages.Qseq S _ _ Φ.U (HL (h2D hD q.1) f) c‖ ≤ 0
    rw [Qseq_h2_far hD q.2 hRM2 hmM hnn Φ.U f c (by rw [hc]; exact hy), norm_zero]
  · -- the bound
    rw [zpow_one]
    have hQs := qsmall_of_adm hΦ
    have hy9 : y.1 ∈ enl q.1 9 := (near_facts hD q.2 y.2 hy).2.1 y.1 (by simp [Blocks.dinf, Blocks.cd_zero])
    have hM0 : 0 ≤ M :=
      (field_nonneg Φ.U β f y).trans (hMb y hy ((dist_single_self (hω q) hy9).trans (by positivity)))
    have hvb : WalkLocal.vectorBlockSpacing S y.1 = SequenceAverages.a0 S * WalkLocal.aB S y := rfl
    have hX0 : 0 ≤ 16 * (S.L : ℝ) ^ 2 * WalkLocal.vectorBlockSpacing S y.1 * M := by
      have := WalkLocal.vectorBlockSpacing_pos S y.1; positivity
    refine Real.sSup_le (fun t ⟨c, hc, ht⟩ => ?_) hX0
    rw [ht]
    have hcy : (WalkLocal.layerInitialCenter c).1 = y.1 := by rw [hc]
    have hy4 : (WalkLocal.layerInitialCenter c).1 ∈ enl q.1 4 := by rw [hcy]; exact hy
    show ‖SequenceAverages.Qseq S _ _ Φ.U (HL (h2D hD q.1) f) c‖ ≤ _
    rw [qseq_rowIndex S Φ.U _ c]
    refine (hQb q Φ hQs c hy4 _).trans ?_
    have hsc := layer_scale hRM2 c
    have hsy : S.toDomSeq.sc (WalkLocal.layerInitialCenter c).1 = S.toDomSeq.sc (initialFine S c) :=
      SmallFieldBlocks.sc_bc (S := S.toDomSeq) _
    -- the bound of a term
    have hterm : ∀ b ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2,
        ‖HL (h2D hD q.1) f b.2 b.1‖ ≤ (S.L : ℝ) ^ 2 * WalkLocal.vectorBlockSpacing S y.1 * M := by
      intro b hb
      have hX0' : 0 ≤ (S.L : ℝ) ^ 2 * WalkLocal.vectorBlockSpacing S y.1 * M := by
        have := WalkLocal.vectorBlockSpacing_pos S y.1; positivity
      by_cases h0 : hWDir S hM hR hD q.1 b.1 = 0
      · have : HL (h2D hD q.1) f b.2 b.1 = 0 := by
          show (((h2D hD q.1 b.1 : ℝ)) : ℂ) • f b.2 b.1 = 0
          simp [h2D, h0]
        rw [this, norm_zero]; exact hX0'
      · set y' : WalkLocal.Bp S := ⟨SmallFieldBlocks.bc S.toDomSeq b.1, SFBounds.bc_mem_detB S b.1⟩ with hy'
        have hy'4 : y'.1 ∈ enl q.1 4 := bc_mem_enl4 hD q.2 h0
        have hbX : b.1 ∈ SFBounds.Xc S c.scale (initialFine S c) c.1.2.2 := (Finset.mem_filter.1 hb).2.1
        have hdF : S.dF y.1 y'.1 ≤ 16 * S.L + 4 := by
          have t1 := S.dF_triangle y.1 (initialFine S c) y'.1
          have t2 := S.dF_triangle (initialFine S c) b.1 y'.1
          have e1 : S.dF y.1 (initialFine S c) ≤ 2 := by
            rw [← hcy, S.dF_comm]; exact SFBounds.dF_bc_le S _
          have e2 := SFBounds.Xc_dF S hRM hR1 (rowIndex_mem S c) (initialFine_mem_Xc c) hbX
          have e3 : S.dF b.1 y'.1 ≤ 2 := SFBounds.dF_bc_le S b.1
          linarith
        have hMy' := hMb y' hy'4 ((dist_single_le (hω q) hy9 y'.1).trans hdF)
        have hbf := blk_field_le Φ.U β (k := 4) f y' (SFBounds.mem_blk_bc S b.1)
        have hscz := (SFBounds.card_QB_bond S hRMn b).2 (rowIndex S c) (rowIndex_mem S c) hb
        have hsc' : S.toDomSeq.sc y'.1 = S.toDomSeq.sc b.1 := SmallFieldBlocks.sc_bc (S := S.toDomSeq) _
        have haB : WalkLocal.aB S y' ≤ (S.L : ℝ) ^ 2 * WalkLocal.aB S y := by
          show (S.L : ℝ) ^ S.toDomSeq.sc y'.1 ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ S.toDomSeq.sc y.1
          rw [← pow_add, hsc']
          refine pow_le_pow_right₀ hL1 ?_
          have : S.toDomSeq.sc y.1 = S.toDomSeq.sc (initialFine S c) := by rw [← hcy]; exact hsy
          change S.toDomSeq.sc b.1 ≤ (rowIndex S c).1 + 1 at hscz
          simp only [rowIndex] at hscz
          omega
        have hN' := field_nonneg Φ.U β f y'
        have haB0 : 0 < SequenceAverages.a0 S * WalkLocal.aB S y' := mul_pos ha0 (pow_pos (by linarith) _)
        have h1 : ‖f b.2 b.1‖ ≤ ‖fun i => f i b.1‖ := norm_le_pi_norm (fun i => f i b.1) b.2
        have h2 := norm_nonneg (fun j : Fin 4 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) Φ.U j.2 (f j.1) b.1)
        have h3 : (SequenceAverages.a0 S * WalkLocal.aB S y')⁻¹ * ‖fun i => f i b.1‖ ≤
            WalkLocal.retainedBlockNorm Φ.U β (.field 4) f y' := by linarith
        rw [inv_mul_le_iff₀ haB0] at h3
        have hh := (toDomainsDirichlet S hM hR hD).pu_mem q.1 (WalkBridge.lift S b.1)
        have hh1 : h2D hD q.1 b.1 ≤ 1 := pow_le_one₀ hh.1 hh.2
        have hh0 : 0 ≤ h2D hD q.1 b.1 := by unfold h2D; positivity
        have hfb : ‖HL (h2D hD q.1) f b.2 b.1‖ ≤ ‖f b.2 b.1‖ := by
          show ‖(((h2D hD q.1 b.1 : ℝ)) : ℂ) • f b.2 b.1‖ ≤ _
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh0]
          exact (mul_le_mul_of_nonneg_right hh1 (norm_nonneg _)).trans_eq (one_mul _)
        rw [hvb]
        have hMN : WalkLocal.retainedBlockNorm Φ.U β (.field 4) f y' ≤ M := hMy'
        calc ‖HL (h2D hD q.1) f b.2 b.1‖ ≤ SequenceAverages.a0 S * WalkLocal.aB S y' *
              WalkLocal.retainedBlockNorm Φ.U β (.field 4) f y' := by linarith
          _ ≤ SequenceAverages.a0 S * ((S.L : ℝ) ^ 2 * WalkLocal.aB S y) * M := by
              have hay : 0 < WalkLocal.aB S y := pow_pos (by linarith) _
              exact mul_le_mul (mul_le_mul_of_nonneg_left haB ha0.le) hMN hN' (by positivity)
          _ = (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * WalkLocal.aB S y) * M := by ring
    have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
    rw [nsmul_eq_mul] at hsum
    have hcard : ((SFBounds.Bq S c.scale (initialFine S c) c.1.2.2).card : ℝ) ≤ 8 * ((S.L : ℝ) ^ c.scale) ^ 4 := by
      exact_mod_cast SFBounds.card_Bq S c.property.1 (initialFine_inLat S c) c.1.2.2
    have hLn : (0 : ℝ) < ((S.L : ℝ) ^ c.scale) ^ 4 := by positivity
    have hY0 : 0 ≤ (S.L : ℝ) ^ 2 * WalkLocal.vectorBlockSpacing S y.1 * M := by
      have := WalkLocal.vectorBlockSpacing_pos S y.1; positivity
    calc 2 * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ∑ b ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2,
          ‖HL (h2D hD q.1) f b.2 b.1‖
        ≤ 2 * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * (8 * ((S.L : ℝ) ^ c.scale) ^ 4 *
            ((S.L : ℝ) ^ 2 * WalkLocal.vectorBlockSpacing S y.1 * M)) := by
          gcongr
          exact hsum.trans (mul_le_mul_of_nonneg_right hcard hY0)
      _ = 16 * (S.L : ℝ) ^ 2 * WalkLocal.vectorBlockSpacing S y.1 * M := by
          field_simp
          ring
  · -- locality
    show LinearMap.toContinuousLinearMap (SequenceAverages.Qseq S _ _ Φ.U ∘ₗ HL (h2D hD q.1)) =
      LinearMap.toContinuousLinearMap (SequenceAverages.Qseq S _ _ Φ'.U ∘ₗ HL (h2D hD q.1))
    congr 1
    refine LinearMap.ext fun f => ?_
    funext c
    show SequenceAverages.Qseq S _ _ Φ.U (HL (h2D hD q.1) f) c = SequenceAverages.Qseq S _ _ Φ'.U (HL (h2D hD q.1) f) c
    by_cases hy4 : (WalkLocal.layerInitialCenter c).1 ∈ enl q.1 4
    · have hball := (layer_near hD q.2 hRM2 hmM c hy4).2
      rw [SequenceAverages.Qseq_apply, SequenceAverages.Qseq_apply]
      have hcrd : crd S c.1.1 c.1.2.1 = crd S c.scale (S.ef (initialFine S c)) := by rw [ef_initialFine]; rfl
      rw [hcrd]
      refine SFLocality.Qcomp_local hnn Φ.U Φ'.U _ c.scale c.1.2.2 _
        (SFBounds.coneB_Xc S hnn (rowIndex_mem S c) fun ν z h1 h2 => ?_)
      have hz9 := hball z ((dist_Xc_le c h1).trans (le_of_eq (by rfl)))
      have hz9' := hball _ ((dist_Xc_le c h2).trans (le_of_eq (by rfl)))
      exact (hEq.2.1 ν z hz9 hz9').1
    · rw [Qseq_h2_far hD q.2 hRM2 hmM hnn Φ.U f c hy4, Qseq_h2_far hD q.2 hRM2 hmM hnn Φ'.U f c hy4]
  · -- holomorphy
    have hQs := qsmall_of_adm hΦ
    refine WalkLocal.triple_linear_family_analyticAt fun f => ?_
    refine AnalyticAt.pi fun c => ?_
    show AnalyticAt ℂ (fun v' => SequenceAverages.Qseq S _ _ (Quad.move U v').U (HL (h2D hD q.1) f) c) v
    by_cases hy4 : (WalkLocal.layerInitialCenter c).1 ∈ enl q.1 4
    · simp only [SequenceAverages.Qseq_apply]
      exact SFAnalytic.Qcomp_analyticAt_active (fun v' => (Quad.move U v').U) (move_val_analyticAt U v)
        (fun l _ => hnn l) _ c.1.1 c.property.1 c.1.2.2 _ (hQG q _ hQs c hy4)
    · have e : ∀ v', SequenceAverages.Qseq S (fun _ => True) (fun W => LogM (W : Mat)) (Quad.move U v').U
          (HL (h2D hD q.1) f) c = 0 := fun v' => Qseq_h2_far hD q.2 hRM2 hmM hnn _ f c hy4
      simp only [e]
      exact analyticAt_const
  · -- covariance
    funext c
    show SequenceAverages.Qseq S _ _ (Φ.U.gauge u) (HL (h2D hD q.1) (fun μ x => Ad (u x) (f μ x))) c =
      Ad (u (initialFine S c)) (SequenceAverages.Qseq S _ _ Φ.U (HL (h2D hD q.1) f) c)
    by_cases hy4 : (WalkLocal.layerInitialCenter c).1 ∈ enl q.1 4
    · have e : HL (h2D hD q.1) (fun μ x => Ad (u x) (f μ x)) = AdF1 u (HL (h2D hD q.1) f) := by
        funext μ x
        show (((h2D hD q.1 x : ℝ)) : ℂ) • Ad (u x) (f μ x) = Ad (u x) ((((h2D hD q.1 x : ℝ)) : ℂ) • f μ x)
        rw [Ad_smul]
      rw [e, SFCov.Qseq_gauge_chart S Φ.U u (fun l _ => hnn l) _ c (hQG q Φ (qsmall_of_adm hΦ) c hy4)
        (hQG q (Φ.gauge u) (qsmall_of_adm hΦ') c hy4)]
      congr 1
      show u (SFCov.ups _ _ _ _ (crd S c.1.1 c.1.2.1)) = u (initialFine S c)
      have hcrd : crd S c.1.1 c.1.2.1 = crd S c.scale (S.ef (initialFine S c)) := by rw [ef_initialFine]; rfl
      rw [hcrd]
      exact congrArg u (BlockFormDirichlet.LayerBump.ups_crd_ef S (j := c.scale) c.property.1 (initialFine_inLat S c))
    · rw [Qseq_h2_far hD q.2 hRM2 hmM hnn _ _ c hy4, Qseq_h2_far hD q.2 hRM2 hmM hnn _ _ c hy4]
      simp [Ad]

end WalkFamilies
end CoreLean

end
