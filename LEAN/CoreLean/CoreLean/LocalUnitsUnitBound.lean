module

public import CoreLean.LocalUnitsField
public import CoreLean.RetainedLandauDivergenceCommutator

@[expose] public section

/-! # `lem:local-units`(iii): the bound of the unit `𝒰_□`

BALABAN_CORE.tex, l. 10047–10051: with `v = G_□f_{𝔰'}`, the Green bounds `eq:divergence-source-bound`,
`eq:divergence-source-holder` for the local sequence of `□` at the weight `1` (`divAt_green_weight_one`) and the bound
of the source norm of `𝔰'` (`cube_source_norm_le`) give `N_y(h_□v) ≤ b·a_y·sup_{y' ∈ 𝐁 ∩ □̃⁴}[𝔰]_{y'}` at the points
`y ∈ 𝐁 ∩ □̃⁴` (`unit_field_le`), the bound `eq:one-cube` with `p = 1`.

The Green bounds are read at the points of the local sequence: `‖v(z)‖ ≤ A/a_z`, `‖D_Vv(z)‖ ≤ A/a_z²`
(`landauValue_sample_le`) with `A = B_d·Ns`, and the `V`-modulus of `D_Vv` at a point `y ∈ 𝐁` of `S` near `□`, which is
a point of the local sequence with the same scale (`cubeTR_point`, `landauLocalHolder_unit_inputs`); near `□` the
spacings are at least `a₀L^{j−1}` (`sc_ge_of_near`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  Transports LatticePaths

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

include hme heM in
/-- **The spacings of the reblocked local sequence within `3s_j` of the centre** are at least `a₀L^{j−1}`. -/
lemma spacing_ge_near {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    {z : Site (SequenceAverages.N0 S)} (hz : dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) ≤
      vectorBlockSpacing (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) z := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hsc := cubeTR_sc_eq hme heM (inD_of_inDdir S hM hR hD hq) hm hz
  have hge := sc_ge_of_near hM hR (inD_of_inDdir S hM hR hD hq) (x := z) (by
    have := sM_pos (S := S) q.1; linarith)
  show SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) ≤
    SequenceAverages.a0 S * (S.L : ℝ) ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc z
  rw [hsc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (SequenceAverages.a0_pos S).le

omit [NeZero N] in
include hme heM in
/-- **A point of `𝐁` of `S` within `3s_j` of the centre** is a point of `𝐁` of the reblocked local sequence, with the
same scale. -/
lemma cubeTR_point_rev {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (y : WalkLocal.Bp S) (hy : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    y.1 ∈ detB (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq ∧
      (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y.1 = S.toDomSeq.sc y.1 := by
  have hsc := cubeTR_sc_eq hme heM (inD_of_inDdir S hM hR hD hq) hm hy
  refine ⟨?_, hsc⟩
  have h1 := (mem_detB_iff_inLat S y.1).1 y.2
  rw [← hsc] at h1
  exact (mem_detB_iff_inLat (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) y.1).2 h1

/-- `K_h = 776·max(C₁, 3)L + 3`, the constant of the first differences of `h_□`. -/
def unitKh (C1 : ℝ) (L : ℕ) : ℝ := 776 * max C1 3 * L + 3

/-- The constant of `field_hv_le`. -/
def unitCf (C1 C2 : ℝ) (L : ℕ) : ℝ :=
  (2 + unitKh C1 L) + ((9 * (1 + unitKh C1 L) +
    5 * (5 * unitKh C1 L + (1000 * C2 + 6000000 * max C1 3 ^ 2) * (L : ℝ) ^ 2)) +
      (2 + 2 * Real.exp 8) * (1 + unitKh C1 L))

include hme heM in
/-- **The field norm of `h_□v` from the Green bounds of `v`** at the reblocked local sequence (weight `1`): if
`‖v‖_{(−1)}, ‖D_Vv‖_{(−2)} ≤ A` (`landauFieldNorm`), the local Hölder norm of `D_Vv` is at most `A`, and `v` vanishes
off the Dirichlet domain `ef⁻¹(Ω) ⊂ ef⁻¹(Ω_D)`, then `N_y(h_□v) ≤ C_f A/(a₀L^{j−1})²` at every `y ∈ 𝐁`
(`field_hv_le` with `A₂ = A/(a₀L^{j−1})²`). -/
lemma field_from_green {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m')
    (hLT : 10 < S.L ^ S.mT) (U V : Config N (SequenceAverages.N0 S))
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (B B' : Form1 N (SequenceAverages.N0 S)) {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B μ x‖ ≤ ε)
    (hB' : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B' μ x‖ ≤ ε)
    (hU : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      U.val b = ((RetainedUnit.W2 (0 : Form1 N _) B).gauge u).val b)
    (hV : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      V.val b = ((RetainedUnit.W2 (0 : Form1 N _) B').gauge u).val b)
    (hsmall : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * ε ≤ 1 / 2)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (Ω : Set (Tor (ellT S.L S.mT))) (hΩ : ∀ z, S.ef z ∈ Ω → S.ef z ∈ ΩD)
    (hUV : ∀ μ z, z ∈ S.ef ⁻¹' Ω ∨ z + unit _ μ ∈ S.ef ⁻¹' Ω → U μ z = V μ z)
    (v : Form1 N (SequenceAverages.N0 S)) (hv0 : ∀ i z, z ∉ S.ef ⁻¹' Ω → v i z = 0) {A β : ℝ} (hA0 : 0 ≤ A)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hFA : landauFieldNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V (fun _ => 1) v ≤ A)
    (hGA : retainedDivergenceOperatorGradientNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      V (fun _ => 1) β v ≤ A)
    (y : WalkLocal.Bp S) :
    WalkLocal.retainedBlockNorm U β (.field 4) (fun i x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • v i x) y ≤
      unitCf C1 C2 S.L * (A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2) := by
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hā : 0 < SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) :=
    mul_pos ha0 (pow_pos (by exact_mod_cast S.Lpos) _)
  have hs := sM_pos (S := S) q.1
  -- the values
  have hval : ∀ i z, dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 →
      ‖v i z‖ ≤ SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) *
        (A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2) := by
    intro i z hz
    have h1 := landauValue_sample_le (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (fun _ => 1) (-1) v i z
    have h2 : landauValueNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
        (fun _ => 1) (-1) v ≤ landauFieldNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
          V (fun _ => 1) v := le_max_left _ _
    have hsp := spacing_ge_near hme heM hD hq hm hz
    have hw : landauSiteWeight (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
        (fun _ => 1) z = 1 := rfl
    rw [hw, one_mul, show (-(-1 : ℝ)) = 1 by norm_num, Real.rpow_one] at h1
    have h3 := h1.trans (h2.trans hFA)
    have h4 : SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) * ‖v i z‖ ≤ A :=
      (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans h3
    have e : SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) *
        (A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2) =
        A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) := by
      field_simp
    rw [e, le_div_iff₀ hā, mul_comm]
    exact h4
  -- the differences
  have hDsup : ∀ μ i z, dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 →
      ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) z‖ ≤
        A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2 := by
    intro μ i z hz
    have h1 := landauValue_sample_le (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (fun _ => 1) (-2) (fun j : Fin 4 × Fin 4 =>
        Dfw (PairConcrete.aC (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)) V j.1 (v j.2)) (μ, i) z
    have h2 : landauValueNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
        (fun _ => 1) (-2) (fun j : Fin 4 × Fin 4 =>
          Dfw (PairConcrete.aC (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)) V j.1 (v j.2)) ≤
        landauFieldNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
          V (fun _ => 1) v := le_max_right _ _
    have hsp := spacing_ge_near hme heM hD hq hm hz
    have hw : landauSiteWeight (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
        (fun _ => 1) z = 1 := rfl
    rw [hw, one_mul, show (-(-2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
    have h3 := h1.trans (h2.trans hFA)
    have h4 : (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2 *
        ‖Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) z‖ ≤ A :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hā.le hsp 2) (norm_nonneg _)).trans h3
    rw [le_div_iff₀ (pow_pos hā 2), mul_comm]
    exact h4
  -- the moduli at the points of `𝐁` near the cube
  have hDmod : ∀ y : WalkLocal.Bp S, dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 7 / 4 * sM S q.1 →
      S.toDomSeq.sc y.1 ≤ (q.1 : ℕ) + 1 → ∀ μ i x x' (γ : List (Bond (SequenceAverages.N0 S))),
      Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 → Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 → x ≠ x' →
      Blocks.d1 x x' ≤ S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ‖Ad (V.hol γ) (Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) x') -
          Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) x‖ ≤
        ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ β *
          (A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2) := by
    intro y hyc hscy μ i x x' γ hx hx' hne hd hp
    obtain ⟨hyT, hscT⟩ := cubeTR_point_rev hme heM hD hq hm y (by linarith)
    have hxT : Blocks.dinf x y.1 <
        S.L ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y.1 := by
      rw [hscT]; exact hx
    have hx'T : Blocks.dinf x' y.1 <
        S.L ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y.1 := by
      rw [hscT]; exact hx'
    have hdT : Blocks.d1 x x' ≤
        S.L ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y.1 := by
      rw [hscT]; exact hd
    have hin := (landauLocalHolder_unit_inputs (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      V (fun j : Fin 4 × Fin 4 =>
        Dfw (PairConcrete.aC (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)) V j.1 (v j.2))
      ⟨y.1, hyT⟩ hGA).2 (μ, i) x x' γ hxT hx'T hne hdT hp
    have haB : WalkLocal.aB (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) ⟨y.1, hyT⟩ =
        WalkLocal.aB S y := by
      show (S.L : ℝ) ^ (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).toDomSeq.sc y.1 =
        (S.L : ℝ) ^ S.toDomSeq.sc y.1
      rw [hscT]
    have hge := sc_ge_of_near hM hR (inD_of_inDdir S hM hR hD hq) (x := y.1) (by linarith)
    have hspy : SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) ≤ SequenceAverages.a0 S * WalkLocal.aB S y := by
      show _ ≤ SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) ha0.le
    have hAA : A / (SequenceAverages.a0 S * WalkLocal.aB S y) ^ 2 ≤
        A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2 :=
      div_le_div_of_nonneg_left hA0 (pow_pos hā 2) (pow_le_pow_left₀ hā.le hspy 2)
    have hrat : 0 ≤ ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ β :=
      Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (WalkLocal.aB_pos S y).le) _
    have hin' : ‖Ad (V.hol γ) (Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) x') -
        Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) V μ (v i) x‖ ≤
        ((Blocks.d1 x x' : ℝ) / WalkLocal.aB S y) ^ β * (A / (SequenceAverages.a0 S * WalkLocal.aB S y) ^ 2) := by
      rw [← haB]
      exact hin
    exact hin'.trans (mul_le_mul_of_nonneg_left hAA hrat)
  have hDset : ∀ z ∈ S.ef ⁻¹' Ω, S.ef z ∈ ΩD := fun z hz => hΩ z hz
  have hmain := field_hv_le hme heM hD hq hLT U V u hu B B' hε hB hB' hU hV hsmall hC10 hC1 hC20 hC2 v
    (S.ef ⁻¹' Ω) hDset hv0 (div_nonneg hA0 (sq_nonneg _)) hUV hval hDsup hβ0 hβ1 hDmod y
  exact hmain

include hme heM in
/-- **The bound `eq:one-cube` of the unit `𝒰_□`** (core l. 10051, `p = 1`): for `v = G_Vf(V; 𝔰')`, the Green
operator of the reblocked local sequence at its frame `V` applied to the current of `𝔰' = (h_□K, h_□ψ, h_□p + c)`,
`N_y(h_□v) ≤ C_f B_d L⁶(21 + 27K_h)·a_y·M` at the points `y ∈ 𝐁 ∩ □̃⁴`, where `M` bounds `[𝔰]_{y'}` on `𝐁 ∩ □̃⁴` and
`B_d` is the constant of `prop:divergence-operators` at the pair. -/
theorem unit_field_le {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) {m : ℕ} (hm : m ≤ m') (hLT : 10 < S.L ^ S.mT)
    (U U' V : Config N (SequenceAverages.N0 S)) (X : Form1 N (SequenceAverages.N0 S))
    (Ω : Set (Tor (ellT S.L S.mT))) (hΩ : ∀ z, S.ef z ∈ Ω → S.ef z ∈ ΩD)
    (hVdef : V = AverageHolo.moveC U'
      (truncD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) (S.ef ⁻¹' Ω) X))
    {K₀ : Form2 N (SequenceAverages.N0 S)} {ψ₀ : Form0 N (SequenceAverages.N0 S)}
    {p₀ : Form1 N (SequenceAverages.N0 S)} {δ Bg θ Bd κ γb CT α₁ β γ CQ : ℝ}
    (hDiv : RetainedDivergenceOperatorsAt (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      hG Ω U' X K₀ ψ₀ p₀ δ Bg θ Bd κ γb CT α₁ β γ CQ)
    (hδ : 0 ≤ δ) (hBd : 0 ≤ Bd) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (B B' : Form1 N (SequenceAverages.N0 S)) {ε : ℝ} (hε : 0 ≤ ε)
    (hB : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B μ x‖ ≤ ε)
    (hB' : ∀ μ x, x ∈ enl q 5 → x + unit _ μ ∈ enl q 5 → ‖B' μ x‖ ≤ ε)
    (hU : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      U.val b = ((RetainedUnit.W2 (0 : Form1 N _) B).gauge u).val b)
    (hV : ∀ b : Bond (SequenceAverages.N0 S), b.site ∈ enl q 5 ∧ b.plus ∈ enl q 5 →
      V.val b = ((RetainedUnit.W2 (0 : Form1 N _) B').gauge u).val b)
    (hsmall : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * ε ≤ 1 / 2)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    (hUV : ∀ μ z, z ∈ S.ef ⁻¹' Ω ∨ z + unit _ μ ∈ S.ef ⁻¹' Ω → U μ z = V μ z)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))
    {M : ℝ} (hM0 : 0 ≤ M) (hS : ∀ y' : WalkLocal.Bp S, y'.1 ∈ enl q 4 → (divKind β).blk U s y' ≤ M)
    (y : WalkLocal.Bp S) (hy : y.1 ∈ enl q 4) :
    WalkLocal.retainedBlockNorm U β (.field 4) (fun i x => ((hWDir S hM hR hD q x : ℝ) : ℂ) •
        GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
          (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' Ω) (PairConcrete.aC_ne _)
          (landauDivergenceCurrent (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V
            (fun μ ν x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.1 μ ν x)
            (fun x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.1 x)
            ((fun μ x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.2 μ x) +
              WalkLocal.leibnizC (PairConcrete.aC S) U (hWDir S hM hR hD q) s.1 s.2.1)) i x) y ≤
      unitCf C1 C2 S.L * Bd * (S.L : ℝ) ^ 6 * (21 + 27 * unitKh C1 S.L) *
        WalkLocal.vectorBlockSpacing S y.1 * M := by
  -- the field `v` and the Green bounds
  set K' : Form2 N (SequenceAverages.N0 S) := fun μ ν x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.1 μ ν x with hK'
  set ψ' : Form0 N (SequenceAverages.N0 S) := fun x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.1 x with hψ'
  set p' : Form1 N (SequenceAverages.N0 S) := (fun μ x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.2 μ x) +
    WalkLocal.leibnizC (PairConcrete.aC S) U (hWDir S hM hR hD q) s.1 s.2.1 with hp'
  have hNs := cube_source_norm_le hme heM hD hq hm (by omega) U V u hu B B' hε hB hB' hU hV hsmall hC10 hC1 hβ1 s hM0
    hS
  have hGr := divAt_green_weight_one hG hDiv hδ K' ψ' p'
  dsimp only at hGr
  have hF : landauFieldNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V (fun _ => 1)
      (GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
        (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' Ω) (PairConcrete.aC_ne _)
        (landauDivergenceCurrent (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V K' ψ' p')) ≤
      Bd * retainedDivergenceOperatorSourceNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
        V (fun _ => 1) β K' ψ' p' := by
    subst hVdef
    exact hGr.1
  have hGd : retainedDivergenceOperatorGradientNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      V (fun _ => 1) β
      (GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
        (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' Ω) (PairConcrete.aC_ne _)
        (landauDivergenceCurrent (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V K' ψ' p')) ≤
      Bd * retainedDivergenceOperatorSourceNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
        V (fun _ => 1) β K' ψ' p' := by
    subst hVdef
    exact hGr.2
  set E : ℝ := (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) ^ 3 * (21 + 27 * unitKh C1 S.L) * M with hE
  have hE0 : 0 ≤ E := by
    have : 0 ≤ unitKh C1 S.L := by
      unfold unitKh
      have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
      positivity
    have := SequenceAverages.a0_pos S
    positivity
  have hNsE : retainedDivergenceOperatorSourceNorm (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      V (fun _ => 1) β K' ψ' p' ≤ E := hNs
  set A : ℝ := Bd * E with hA
  have hA0 : 0 ≤ A := mul_nonneg hBd hE0
  have hFA := hF.trans (mul_le_mul_of_nonneg_left hNsE hBd)
  have hGA := hGd.trans (mul_le_mul_of_nonneg_left hNsE hBd)
  have hv0 : ∀ i z, z ∉ S.ef ⁻¹' Ω →
      (GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
        (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' Ω) (PairConcrete.aC_ne _)
        (landauDivergenceCurrent (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V K' ψ' p'))
        i z = 0 := fun i z hz =>
    GsD_out hG (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V 1 (S.ef ⁻¹' Ω) _ _ i hz
  have hmain := field_from_green hme heM hD hq hm hLT U V u hu B B' hε hB hB' hU hV hsmall hC10 hC1 hC20 hC2 Ω hΩ
    hUV _ hv0 hA0 hβ0 hβ1 hFA hGA y
  refine hmain.trans ?_
  -- the constant: `A/(a₀L^{j−1})² ≤ B_dL⁶(21 + 27K_h)a_yM`
  have ha0 := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hā : 0 < SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) :=
    mul_pos ha0 (pow_pos (by exact_mod_cast S.Lpos) _)
  have hKh0 : 0 ≤ unitKh C1 S.L := by
    unfold unitKh
    have : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
    positivity
  have hCf0 : 0 ≤ unitCf C1 C2 S.L := by
    unfold unitCf
    positivity
  have hLL : SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) ≤
      (S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) := by
    have h1 : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hL1 (by omega)
    calc SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) ≤
          SequenceAverages.a0 S * ((S.L : ℝ) ^ 2 * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) :=
          mul_le_mul_of_nonneg_left h1 ha0.le
      _ = _ := by ring
  have hy10 : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ 10 * sM S q.1 := by
    have h1 : dist (S.ef y.1) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy
    have := sM_pos (S := S) q.1
    push_cast at h1
    linarith
  have hge := sc_ge_of_near hM hR (inD_of_inDdir S hM hR hD hq) (x := y.1) hy10
  have hāy : SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1) ≤ WalkLocal.vectorBlockSpacing S y.1 := by
    show _ ≤ SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc y.1
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) ha0.le
  have hcube : (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) ^ 3 /
      (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2 ≤
      (S.L : ℝ) ^ 6 * (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) := by
    rw [div_le_iff₀ (pow_pos hā 2)]
    calc (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) ^ 3 ≤
          ((S.L : ℝ) ^ 2 * (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1))) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hLL 3
      _ = _ := by ring
  have hfac0 : 0 ≤ unitCf C1 C2 S.L * Bd * (21 + 27 * unitKh C1 S.L) * M := by positivity
  calc unitCf C1 C2 S.L * (A / (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2) =
        unitCf C1 C2 S.L * Bd * (21 + 27 * unitKh C1 S.L) * M *
          ((SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) + 1)) ^ 3 /
            (SequenceAverages.a0 S * (S.L : ℝ) ^ ((q.1 : ℕ) - 1)) ^ 2) := by
        rw [hA, hE]
        ring
    _ ≤ unitCf C1 C2 S.L * Bd * (21 + 27 * unitKh C1 S.L) * M *
          ((S.L : ℝ) ^ 6 * WalkLocal.vectorBlockSpacing S y.1) := by
        refine mul_le_mul_of_nonneg_left (hcube.trans ?_) hfac0
        exact mul_le_mul_of_nonneg_left hāy (by positivity)
    _ = _ := by ring

/-- `h·f_𝔰 = f_{𝔰'}` with `𝔰' = (hK, hψ, hp + c)` (`fSource_eq`, `leibniz_current`). -/
lemma HL_fSource_eq (U : Config N (SequenceAverages.N0 S)) (h : Site (SequenceAverages.N0 S) → ℝ)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) :
    HL h (fSource U (K, ψ, p)) =
      landauDivergenceCurrent U (fun μ ν x => ((h x : ℝ) : ℂ) • K μ ν x) (fun x => ((h x : ℝ) : ℂ) • ψ x)
        ((fun μ x => ((h x : ℝ) : ℂ) • p μ x) + WalkLocal.leibnizC (PairConcrete.aC S) U h K ψ) := by
  rw [fSource_eq, HL_apply]
  exact leibniz_current _ U _ K ψ p

/-- **`G` reads the current on `D` only**: `G_V f(𝐔; 𝔰) = G_V f(V; 𝔰)` if `𝐔 = V` on the bonds of `nearD D`
(`cinv_P`, `piF1_current_congr`). -/
lemma GsD_current_frame {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom) {D : Set (Site (SequenceAverages.N0 T))}
    {U V : Config N (SequenceAverages.N0 T)} (hUV : ∀ μ x, x ∈ nearD T D → U μ x = V μ x)
    (W : Config N (SequenceAverages.N0 T)) (K : Form2 N (SequenceAverages.N0 T)) (ψ : Form0 N (SequenceAverages.N0 T))
    (p : Form1 N (SequenceAverages.N0 T)) :
    GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) W 1 D (PairConcrete.aC_ne T)
        (landauDivergenceCurrent U K ψ p) =
      GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) W 1 D (PairConcrete.aC_ne T)
        (landauDivergenceCurrent V K ψ p) := by
  unfold GsD
  rw [← CompressedInverse.cinv_P (piF1_idem hG D), piF1_current_congr hG hUV,
    CompressedInverse.cinv_P (piF1_idem hG D)]

/-- **The unit as `h_□` times the Green operator at the frame** (core l. 10047): if `𝐔` and the frame `V` agree on the
bonds of `nearD D`, `D` the Dirichlet domain of the local sequence, then
`𝒰_□𝔰 = h_□G_□h_□f_𝔰 = h_□·G_V f(V; 𝔰')` with `𝔰' = (h_□K, h_□ψ, h_□p + c)`: `h_□f_𝔰 = f_{𝔰'}` (`leibniz_current`),
`G_□ = G_𝐔 = G_V` for the reblocked local sequence (`vectorCubeGreen_eq_GsD`, `GsD_frame_congr`), and `G` reads its
input on `D` only, where the currents at `𝐔` and `V` agree (`cinv_P`, `piF1_current_congr`). -/
lemma unitU_eq {G : GaugeGroup N} (hG : G.LieInput) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {m : ℕ} (hm : m ≤ m') (U V : Config N (SequenceAverages.N0 S))
    (hRM : 2 * ((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L : ℝ) ≤
      (((cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).R *
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).L ^
          (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mM : ℕ) : ℝ))
    (hn : ∀ l, 4 * hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) + 4 ≤
      MultiscaleAverages.nn (hS (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm))
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).mT
        (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm).k l)
    (hWideD : WideDom (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q))
    (hUV : ∀ μ x, x ∈ nearD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm)
      (scalarCubeDir (S := S) hM hR hme heM hD q) → U μ x = V μ x)
    (s : Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    unitU (hD := hD) hme heM hG q U s =
      HL (hWDir S hM hR hD q)
        (GsD (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hG (fun _ => True)
          (fun W => LogM (W : Mat)) V 1 (scalarCubeDir (S := S) hM hR hme heM hD q) (PairConcrete.aC_ne _)
          (landauDivergenceCurrent (S := cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) V
            (fun μ ν x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.1 μ ν x)
            (fun x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.1 x)
            ((fun μ x => ((hWDir S hM hR hD q x : ℝ) : ℂ) • s.2.2 μ x) +
              WalkLocal.leibnizC (PairConcrete.aC S) U (hWDir S hM hR hD q) s.1 s.2.1))) := by
  obtain ⟨K, ψ, p⟩ := s
  simp only [unitU, LinearMap.comp_apply]
  rw [HL_fSource_eq, vectorCubeGreen_eq_GsD hM hR hme heM hD hG U hq hm, GsD_frame_congr hG hRM hn hWideD hUV]
  exact congrArg _ (GsD_current_frame hG (cubeTR hM hR hme heM (r := 0) (inD_of_inDdir S hM hR hD hq) hm) hUV V _ _ _)

end WalkFamilies
end CoreLean

end
