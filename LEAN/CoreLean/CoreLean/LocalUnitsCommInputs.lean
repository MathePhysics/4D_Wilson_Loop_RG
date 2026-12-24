module

public import CoreLean.LocalUnitsPointwise
public import CoreLean.LocalUnitsCurvature

@[expose] public section

/-! # `lem:local-units`(iii): the inputs of the vector commutator at the pairs of `𝔔_u`

BALABAN_CORE.tex, l. 10051: the commutator `K(h_□)v` is bounded by `lem:vector-commutator`(i), "whose proof uses the
configuration on `□̃⁵` only, through the gauge of the cube, and the first bound `eq:average-kernels`, which applies at the
pairs of `𝔔_u(□)`". Here the inputs of `retained_vector_commutator_pointwise_loc` at a bond `(x, μ)` whose stencil meets
`{h_□ ≠ 0}`:

* the stencil and its neighbours lie within `(3/4)s_j` of the centre of `□` (`stencil_active_near`);
* the transports of `𝐔 = (e^{iB})^u` along one bond of `□̃⁵` change norms by a factor at most `2` if `‖B‖ ≤ 1/4`
  (`norm_Ad_val_frame_two`, `link_two_of_frame`);
* the boxes of the layer bonds through `(x, μ)` have their initial block centres in `□̃⁴` (`layer_center_near_of_box`),
  so the kernel bound of `Q` at them is the one of (ii) (`hQ_of_layer`);
* a configuration small on `Q` in the sense of `𝔔_u` (`smallCfg`) is small in the sense of `SmallOn`
  (`smallOn_of_smallCfg`), which gives the plaquette bound of the curvature row. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths AverageHolo RelativeAverage RegularAverages WalkLocal

variable {N : ℕ} [NeZero N] {n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] [NeZero n] in
/-- `1 + 2(e^t − 1)e^t ≤ 2` for `0 ≤ t ≤ 1/4` (`e^t ≤ 1/(1 − t) ≤ 4/3`). -/
lemma two_exp_sub_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 4) : 1 + 2 * (Real.exp t - 1) * Real.exp t ≤ 2 := by
  have hb := Real.exp_bound_div_one_sub_of_interval h0 (by linarith : t < 1)
  have hden : 0 < 1 - t := by linarith
  have he : Real.exp t ≤ 4 / 3 := hb.trans (by rw [div_le_iff₀ hden]; linarith)
  have he1 : 1 ≤ Real.exp t := Real.one_le_exp h0
  have hp := mul_le_mul (show Real.exp t - 1 ≤ 1 / 3 by linarith) he (by linarith) (by norm_num)
  nlinarith

/-- **The transport along one bond of `Q`** changes norms by a factor at most `2` if `ε ≤ 1/4`. -/
lemma norm_Ad_val_frame_two (U : Config N n) (u : Site n → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (Q : Set (Site n)) (B : Form1 N n)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hB : ∀ μ x, x ∈ Q → x + unit n μ ∈ Q → ‖B μ x‖ ≤ ε)
    (hU : ∀ b : Bond n, b.site ∈ Q ∧ b.plus ∈ Q → U.val b = ((W2 (0 : Form1 N n) B).gauge u).val b)
    (b : Bond n) (hb : b.site ∈ Q ∧ b.plus ∈ Q) (Z : Mat) : ‖Ad (U.val b) Z‖ ≤ 2 * ‖Z‖ := by
  have h := norm_Ad_hol_frame_le U u hu Q B hε hB hU [b] b.site ⟨rfl, trivial⟩
    (fun b' hb' => by
      rw [List.mem_singleton] at hb'
      subst hb'
      exact hb) Z
  rw [hol_cons, hol_nil, mul_one] at h
  simp only [List.length_singleton, Nat.cast_one, one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (two_exp_sub_le hε hε1) (norm_nonneg _))

/-- **The transports of a link and of its inverse** at a bond with both ends in `Q` change norms by at most `2`. -/
lemma link_two_of_frame (U : Config N n) (u : Site n → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (Q : Set (Site n)) (B : Form1 N n)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) (hB : ∀ μ x, x ∈ Q → x + unit n μ ∈ Q → ‖B μ x‖ ≤ ε)
    (hU : ∀ b : Bond n, b.site ∈ Q ∧ b.plus ∈ Q → U.val b = ((W2 (0 : Form1 N n) B).gauge u).val b)
    {ν : Fin 4} {z : Site n} (hz : z ∈ Q) (hz' : z + unit n ν ∈ Q) (Z : Mat) :
    ‖Ad (U ν z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν z)⁻¹ Z‖ ≤ 2 * ‖Z‖ := by
  constructor
  · have h := norm_Ad_val_frame_two U u hu Q B hε hε1 hB hU ⟨z, ν, true⟩ ⟨hz, hz'⟩ Z
    simpa [Config.val] using h
  · have hp : (⟨z + unit n ν, ν, false⟩ : Bond n).plus = z := by
      simp [Bond.plus]
    have h := norm_Ad_val_frame_two U u hu Q B hε hε1 hB hU ⟨z + unit n ν, ν, false⟩
      ⟨hz', by rw [hp]; exact hz⟩ Z
    simpa [Config.val] using h

end RetainedUnit

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))}

/-- `(2L·L^j + 3)a₀ ≤ s_j/12` when `12L² ≤ L^M`. -/
lemma stencil_scale_le (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (j : ℕ) :
    ((2 * S.L * S.L ^ j + 3 : ℕ) : ℝ) * SequenceAverages.a0 S ≤ sM S j / 12 := by
  have ha0 := SequenceAverages.a0_pos S
  have hsp : sM S j = ((S.L ^ S.mM : ℕ) : ℝ) * ((S.L : ℝ) ^ j * SequenceAverages.a0 S) := rfl
  have h1 : (12 : ℝ) * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hML
  have hp : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hP : (3 : ℝ) ≤ (S.L : ℝ) * (S.L : ℝ) ^ j := by nlinarith
  have hQ : 0 ≤ ((S.L : ℝ) - 3) * ((S.L : ℝ) * (S.L : ℝ) ^ j) := mul_nonneg (by linarith) (by positivity)
  have h2 : ((2 * S.L * S.L ^ j + 3 : ℕ) : ℝ) ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ j := by
    push_cast
    nlinarith
  rw [hsp]
  calc ((2 * S.L * S.L ^ j + 3 : ℕ) : ℝ) * SequenceAverages.a0 S
      ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ j * SequenceAverages.a0 S := mul_le_mul_of_nonneg_right h2 ha0.le
    _ = (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ j * SequenceAverages.a0 S) := by ring
    _ ≤ ((S.L ^ S.mM : ℕ) : ℝ) / 12 * ((S.L : ℝ) ^ j * SequenceAverages.a0 S) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

/-- **The stencil of a bond where `h_□` is active**: if `h_□(z) ≠ 0` at a site `z` of the stencil of `x`
(`|z − x|_∞ ≤ 2L·L^j`), every `w` with `|w − x|_∞ ≤ 3` lies within `(3/4)s_j` of the centre of `□`. -/
lemma stencil_active_near (hD : GridDirichlet S hM hR ΩD) (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) {q : Cube S hM hR}
    {x z w : Site (SequenceAverages.N0 S)} (hz : z ∈ retainedVectorStencil q.1 x)
    (h0 : hWDir S hM hR hD q z ≠ 0) (hw : Blocks.dinf w x ≤ 3) :
    dist (S.ef w) (cubeC hM hR (q := q)) ≤ 3 / 4 * sM S q.1 := by
  have hzc := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have hzx : Blocks.dinf z x ≤ 2 * S.L * S.L ^ (q.1 : ℕ) := hz
  have hwz : Blocks.dinf w z ≤ 2 * S.L * S.L ^ (q.1 : ℕ) + 3 := by
    have ht := Blocks.dinf_triangle w x z
    rw [Blocks.dinf_comm x z] at ht
    omega
  have hd : dist (S.ef w) (S.ef z) ≤ sM S q.1 / 12 := by
    rw [dist_ef_le_dinf]
    have h1 : (Blocks.dinf w z : ℝ) ≤ ((2 * S.L * S.L ^ (q.1 : ℕ) + 3 : ℕ) : ℝ) := by exact_mod_cast hwz
    exact (mul_le_mul_of_nonneg_right h1 (eta_pos (k := S.k) S.Lpos).le).trans (stencil_scale_le hML q.1)
  have t := dist_triangle (S.ef w) (S.ef z) (cubeC hM hR (q := q))
  linarith

/-- **A configuration small on `Q` in the sense of `𝔔_u`** (`U = e^{iB}U₀` on `Q` with `SmallWith`) **is small in
the sense of `SmallOn`** with the same numbers. -/
lemma smallOn_of_smallCfg {G : GaugeGroup N} {j : ℕ} {Q : Set (Site (SequenceAverages.N0 S))}
    {U : Config N (SequenceAverages.N0 S)} {α α₁ : ℝ} (h : smallCfg G j Q U α α₁) :
    WalkLocal.SmallOn G S j Q U α α₁ := by
  obtain ⟨U0, B, hU, A, v, hv, hA, hB, hg, hval, hdiff⟩ := h
  refine ⟨U0, B, A, v, hv, hA, hB, fun μ x hx hx' => hU μ x hx hx', hg, hval,
    fun μ ν x hx hν hμ hμν => ?_⟩
  have hL : 0 ≤ (S.L : ℝ) ^ j := by positivity
  obtain ⟨h1, h2⟩ := hdiff μ μ ν x hx hμ hν hμ hμν
  exact ⟨le_trans (le_add_of_nonneg_left (mul_nonneg hL (norm_nonneg _))) h1,
    le_trans (le_add_of_nonneg_left (mul_nonneg hL (norm_nonneg _))) h2⟩

open BlockFormDirichlet.LayerBump in
/-- **Every box of `QB` is the box of a layer bond**: `rowIndex` maps the layer bonds onto `QB`. -/
lemma rowIndex_surj_QB (w : ℕ × Site (SequenceAverages.N0 S) × Fin 4) (hw : w ∈ QB S) :
    ∃ c : SequenceIndex.LBond S, rowIndex S c = w := by
  classical
  obtain ⟨j, y, μ⟩ := w
  simp only [QB, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
    and_true] at hw
  obtain ⟨hj, hy, hb⟩ := hw
  have hBond : SequenceIndex.IsLayerBond S (j, S.ef y, μ) := by
    refine ⟨by omega, S.ef_mem_TL_of hy, ?_⟩
    unfold SeqDom.IsLayerBond at hb
    rw [SFBounds.bend_eq_step] at hb
    exact hb.2
  let c : SequenceIndex.LBond S := ⟨(j, S.ef y, μ), hBond⟩
  have he : initialFine S c = y := by
    apply Lattices.emb_injective S.Lpos (N0_eq S)
    exact ef_initialFine S c
  exact ⟨c, by simp only [rowIndex, he]; rfl⟩

open BlockFormDirichlet.LayerBump in
/-- **The initial block centre of a layer bond whose box meets the neighbourhood `2s_j` of the centre** lies in
`□̃⁴`: the scale of the bond is at most `j + 2` (`Xc_scale`, `sc_le_of_near10`), its box lies within `2a_n ≤ 2s_j` of
its initial site, and that site within `a_{j(y)} ≤ s_j` of its block centre (`layer_scale`, `pow_a0_le_sM`). -/
lemma layer_center_near_of_box (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hmM : 2 ≤ S.mM) (c : SequenceIndex.LBond S) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SFBounds.Xc S c.scale (initialFine S c) c.1.2.2)
    (hxc : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1) :
    (WalkLocal.layerInitialCenter c).1 ∈ enl q 4 := by
  have hs := sM_pos (S := S) q.1
  have hscx : S.toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hscale : c.scale ≤ S.toDomSeq.sc x + 1 := SFBounds.Xc_scale S hRM (rowIndex_mem S c) hx
  have hsy : S.toDomSeq.sc (WalkLocal.layerInitialCenter c).1 = S.toDomSeq.sc (initialFine S c) :=
    SmallFieldBlocks.sc_bc (S := S.toDomSeq) _
  have hsc := layer_scale hRM c
  have han := pow_a0_le_sM (S := S) (n := c.scale) (j := q.1) (by omega) hmM
  have hay := pow_a0_le_sM (S := S) (n := S.toDomSeq.sc (WalkLocal.layerInitialCenter c).1) (j := q.1)
    (by omega) hmM
  have h1 := dist_Xc_le c hx
  have h2 := dist_initial_center c
  have t1 := dist_triangle (S.ef (WalkLocal.layerInitialCenter c).1) (S.ef (initialFine S c)) (S.ef x)
  have t2 := dist_triangle (S.ef (WalkLocal.layerInitialCenter c).1) (S.ef x) (cubeC hM hR (q := q))
  rw [dist_comm] at h2
  rw [dist_comm (S.ef (initialFine S c))] at t1
  show dist (S.ef (WalkLocal.layerInitialCenter c).1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast
  linarith

open BlockFormDirichlet.LayerBump in
/-- **The kernel bound of `Q` at the boxes through a bond near the centre**, in the form of
`retained_vector_commutator_pointwise_loc`, from the kernel bound at the layer bonds whose initial block centre lies in
`□̃⁴` (the hypothesis of (ii), `Qfac_family`). -/
lemma hQ_of_layer [NeZero N] (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hmM : 2 ≤ S.mM) (U : Config N (SequenceAverages.N0 S)) {x : Site (SequenceAverages.N0 S)} (μ : Fin 4)
    (hxc : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 2 * sM S q.1)
    (hQb : ∀ c : SequenceIndex.LBond S, (WalkLocal.layerInitialCenter c).1 ∈ enl q 4 →
      ∀ A : Form1 N (SequenceAverages.N0 S), ‖SFBounds.Qat S U A (rowIndex S c)‖ ≤
        2 * (((S.L : ℝ) ^ c.scale) ^ 4)⁻¹ * ∑ b ∈ SFBounds.Bq S c.scale (initialFine S c) c.1.2.2, ‖A b.2 b.1‖)
    (v : Form1 N (SequenceAverages.N0 S)) (w : ℕ × Site (SequenceAverages.N0 S) × Fin 4) (hw : w ∈ QB S)
    (hxw : (x, μ) ∈ SFBounds.Bq S w.1 w.2.1 w.2.2) :
    ‖SFBounds.Qat S U v w‖ ≤ 2 * (((S.L : ℝ) ^ w.1) ^ 4)⁻¹ * ∑ b ∈ SFBounds.Bq S w.1 w.2.1 w.2.2, ‖v b.2 b.1‖ := by
  obtain ⟨c, rfl⟩ := rowIndex_surj_QB w hw
  have hx : x ∈ SFBounds.Xc S c.scale (initialFine S c) c.1.2.2 := by
    have h := (Finset.mem_filter.1 hxw).2
    exact h.1
  exact hQb c (layer_center_near_of_box hD hq hRM hmM c hx hxc) v

end WalkFamilies
end CoreLean

end
