/-
The bounds of `lem:walk-units`(i) on the blocks of the given sequence (BALABAN_CORE.tex, `lem:walk-cube`(i), (ii)): the
blocks which carry the factors of a cube `□` lie near `□`, where the blocks and the scales of the local sequence are those
of the given one, and the weighted distance of the local sequence is at least that of the given one.

* `S_level`: for an operator at `𝐔` whose Hilbert–Schmidt norm at `x` is that of an operator at `V` applied to
  `Ad_u⁻¹μ`, which depends only on the values within the distance `1` of the support of `h_□` and satisfies a bound of one
  block of the local sequence, the bound `Σ_{z ∈ ptsQ} Ke^{-δd(y, z)}ν_z` for `μ` bounded by `ν_z` on the block of `z`.
-/
import CoreLean.WalkUnitsU

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

set_option maxHeartbeats 6400000 in
/-- **From the frame of the local sequence to the blocks of the given sequence.** -/
theorem S_level [NeZero N] (hM3 : 3 ≤ S.mM) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (AU AV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    {y x : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q)) (hx : bc S.toDomSeq x = y)
    (hAU : ∀ μ, hs (AU μ x) = hs (AV (SFCov.AdL0 (cubeT hM hR hq hme heM) (fun z => (u z)⁻¹) μ) x))
    (hloc : ∀ l l' : Site (SequenceAverages.N0 S) → Mat,
      (∀ z, (∃ w, Blocks.dinf z w ≤ 1 ∧ hW S hM hR q w ≠ 0) → l z = l' z) → AV l x = AV l' x)
    (hframe : y ∈ detB (cubeT hM hR hq hme heM).toDomSeq →
      x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq ((cubeT hM hR hq hme heM).toDomSeq.sc y) y →
      (cubeT hM hR hq hme heM).toDomSeq.sc y = S.toDomSeq.sc y →
      ∀ z ∈ detB (cubeT hM hR hq hme heM).toDomSeq, ∀ (l : Site (SequenceAverages.N0 S) → Mat) (Λ : ℝ), 0 ≤ Λ →
        (∀ x', x' ∉ Blk (cubeT hM hR hq hme heM).toDomSeq ((cubeT hM hR hq hme heM).toDomSeq.sc z) z → l x' = 0) →
        (∀ x', hs (l x') ≤ Λ) →
        hs (AV l x) ≤ K * (Real.exp (-(δ * (cubeT hM hR hq hme heM).dF y z)) * Λ))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → hs (μ x') ≤ ν z) :
    hs (AU μ x) ≤ ∑ z ∈ ptsQ hM hR (q := q), K * (Real.exp (-(δ * S.dF y z)) * ν z) := by
  classical
  set T := cubeT hM hR hq hme heM
  set D := cubeLoc hM hR hme heM (r := 0) hq
  set h := hW S hM hR q
  have hWc := isWalkCube_of_InD hM hR hq
  have hsM := sM_pos (S := S) q.1
  -- the scales of the local sequence agree with the given ones at the sites of the blocks of `ptsQ`
  have hscP : ∀ x', bc S.toDomSeq x' ∈ ptsQ hM hR (q := q) → (D.toSeqDom).toDomSeq.sc x' = S.toDomSeq.sc x' :=
    fun x' hP => sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc x'
      ((near_of_ptsQ hM hR hq hM3 hP rfl).trans (by push_cast; linarith)) n
  have hbcP : ∀ x', bc S.toDomSeq x' ∈ ptsQ hM hR (q := q) → bc (D.toSeqDom).toDomSeq x' = bc S.toDomSeq x' :=
    fun x' hP => by unfold bc; rw [hscP x' hP]; rfl
  have hsc := hscP x (hx ▸ hy)
  -- `y` as a point of the local sequence
  have hbcT : bc (D.toSeqDom).toDomSeq x = y := (hbcP x (hx ▸ hy)).trans hx
  have hyT : y ∈ detB (D.toSeqDom).toDomSeq := hbcT ▸ Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩
  have hxT : x ∈ Blk (D.toSeqDom).toDomSeq ((D.toSeqDom).toDomSeq.sc y) y := by
    have := mem_blk_bc D.toSeqDom x
    rwa [hbcT] at this
  have hscy : (D.toSeqDom).toDomSeq.sc y = S.toDomSeq.sc y := by
    have h1 : (D.toSeqDom).toDomSeq.sc y = (D.toSeqDom).toDomSeq.sc x := by
      have := sc_bc (D.toSeqDom).toDomSeq x
      rwa [hbcT] at this
    have h2 : S.toDomSeq.sc y = S.toDomSeq.sc x := by rw [← hx, sc_bc]
    exact h1.trans (hsc.trans h2.symm)
  -- the argument restricted to the sites within the distance `1` of the support of `h`
  set lam : Site (SequenceAverages.N0 S) → Mat := fun z =>
    if ∃ w, Blocks.dinf z w ≤ 1 ∧ h w ≠ 0 then SFCov.AdL0 T (fun z => (u z)⁻¹) μ z else 0 with hlam
  have hl : AV (SFCov.AdL0 T (fun z => (u z)⁻¹) μ) x = AV lam x :=
    hloc _ _ fun z hz => by simp only [hlam, if_pos hz]
  set Λ : Site (SequenceAverages.N0 S) → ℝ := fun z => if z ∈ ptsQ hM hR (q := q) then ν z else 0 with hΛdef
  have hΛ : ∀ z, 0 ≤ Λ z := fun z => by simp only [hΛdef]; split_ifs; exacts [hν0 z, le_rfl]
  have hbd : ∀ z ∈ detB (D.toSeqDom).toDomSeq, ∀ x' ∈ Blk (D.toSeqDom).toDomSeq ((D.toSeqDom).toDomSeq.sc z) z,
      hs (lam x') ≤ Λ z := by
    intro z hz x₀ hx₀
    obtain ⟨x', hx'e⟩ : ∃ x' : Site (SequenceAverages.N0 S), x' = x₀ := ⟨x₀, rfl⟩
    subst hx'e
    have hx' := hx₀
    by_cases hn : ∃ w : Site (SequenceAverages.N0 S), Blocks.dinf x' w ≤ 1 ∧ h w ≠ 0
    · have hP : bc S.toDomSeq x' ∈ ptsQ hM hR (q := q) := by
        unfold ptsQ
        obtain ⟨w, hw1, hw2⟩ := hn
        refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x', Finset.mem_univ _, rfl⟩, x', rfl, w, ?_, hw2⟩
        exact (Blocks.dinf_comm w x').trans_le hw1
      have hbz : bc (D.toSeqDom).toDomSeq x' = z := bc_of_mem_blk _ hz hx'
      have hbS : bc S.toDomSeq x' = z := (hbcP x' hP).symm.trans hbz
      have hzP : z ∈ ptsQ hM hR (q := q) := hbS ▸ hP
      have hΛz : Λ z = ν z := by simp only [hΛdef]; exact if_pos hzP
      rw [hΛz]
      simp only [hlam, if_pos hn]
      show hs (Ad (u x')⁻¹ (μ x')) ≤ ν z
      have e := hs_Ad_unitary (hu x') (Ad (u x')⁻¹ (μ x'))
      rw [← Ad_mul, mul_inv_cancel, Ad_one] at e
      rw [← e]
      exact hν z hzP x' hbS
    · simp only [hlam, if_neg hn, RegularAverages.hs_zero']
      exact hΛ z
  rw [hAU, hl]
  have hF := frame_sum (D.toSeqDom).toDomSeq AV x (fun z => K * Real.exp (-(δ * T.dF y z)))
    (fun z hz l Λ' hΛ' hs' hb' => by
      show hs (AV l x) ≤ K * Real.exp (-(δ * T.dF y z)) * Λ'
      have := hframe hyT hxT hscy z hz l Λ' hΛ' hs' hb'
      linarith) lam Λ hΛ hbd
  refine hF.trans (le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
    (sum_conv (S := S) (detB (D.toSeqDom).toDomSeq) (ptsQ hM hR (q := q)) K hK (fun z => Real.exp (-(δ * T.dF y z)))
      (fun z => Real.exp (-(δ * S.dF y z))) ν hν0 (fun z => (Real.exp_pos _).le) fun z _ => ?_))
  · show K * Real.exp (-(δ * T.dF y z)) * Λ z = _
    simp only [hΛdef]
    split_ifs <;> ring
  refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hδ))
  exact dF_cube_ge hM hR hme heM hq (le_refl 0 |>.trans (by norm_num)) y z

/-- The factor `F = h_□G'_□h_□` of the cube `□` at the configuration `𝐔` (the local sequence of `□`, `r = 0`). -/
abbrev FU [NeZero N] (U : Config N (SequenceAverages.N0 S)) : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat) :=
  FL (cubeT hM hR hq hme heM) U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) (hW S hM hR q)

/-- The bound `m₁` of the first differences of `h_□` (`hW_first`). -/
abbrev mh1 (C1 : ℝ) : ℝ := (776 * max C1 3 * S.L + 3) / (WalkBridge.toScales S hM hR).s q.1 * eta S.L S.k

/-- The bound `m₂` of the second differences of `h_□` (`hW_second`). -/
abbrev mh2 (C1 C2 : ℝ) : ℝ :=
  (1000 * C2 + 6000000 * max C1 3 ^ 2) * S.L ^ 2 * eta S.L S.k ^ 2 / (WalkBridge.toScales S hM hR).s q.1 ^ 2

include hq in
lemma hW_abs_le (z : Site (SequenceAverages.N0 S)) : |hW S hM hR q z| ≤ 1 := by
  have := hW_mem S hM hR q z
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

include hq in
/-- The sites where `h_□ ≠ 0` lie in the Dirichlet domain of the local sequence. -/
lemma hW_mem_cubeD {z : Site (SequenceAverages.N0 S)} (hz : hW S hM hR q z ≠ 0) :
    z ∈ cubeD (S := S) hM hR hq hme heM := by
  have h1 := dist_lt_of_hW_ne hM hR (q := q) hz
  show dist (S.ef z) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := 0) hq).ρ 0
  have : (cubeLoc hM hR hme heM (r := 0) hq).ρ 0 = (5 + (0 : ℕ) : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) *
      ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i := rfl
  rw [this]
  have h0 : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (sp_pos (k := S.k) S.Lpos i).le)
  have hs := sM_pos (S := S) q.1
  push_cast at h0 ⊢
  linarith

include hq in
/-- The sites of a block of `ptsQ` lie in the Dirichlet domain of the local sequence. -/
lemma ptsQ_mem_cubeD (hM3 : 3 ≤ S.mM) {y x : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q))
    (hx : bc S.toDomSeq x = y) : x ∈ cubeD (S := S) hM hR hq hme heM := by
  have h1 := near_of_ptsQ hM hR hq hM3 hy hx
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := 0) hq).ρ 0
  have : (cubeLoc hM hR hme heM (r := 0) hq).ρ 0 = (5 + (0 : ℕ) : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) *
      ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i := rfl
  rw [this]
  have h0 : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (sp_pos (k := S.k) S.Lpos i).le)
  have hs := sM_pos (S := S) q.1
  push_cast at h0 ⊢
  linarith

set_option maxHeartbeats 12800000 in
/-- **`lem:walk-units`(i) on the blocks of the given sequence**: for `y ∈ ptsQ`, `x` in the block of `y`, and `μ` with
`|μ| ≤ ν_z` on the block of `z`, the values at `x` of `D_{𝐔,ρ}Fμ`, `D^*_{𝐔,ρ}Fμ`, `FD_{𝐔,ρ}μ`, `FD^*_{𝐔,ρ}μ` are at most
`Σ_{z ∈ ptsQ} Cu1·e^{-(7/8)δd(y, z)}ν_z`, and that of `Δ_𝐔Fμ` at most `Σ_{z ∈ ptsQ} Cu2·e^{-(7/8)δd(y, z)}ν_z`, given the
data of `cube_fine_ops_U` for `r = 0`. -/
theorem units_i_S [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    {C1 C2 : ℝ} (hC10 : 0 ≤ C1) (hC1 : ∀ x y, |prof x - prof y| ≤ C1 * |x - y|) (hC20 : 0 ≤ C2)
    (hC2 : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|))
    {y : Site (SequenceAverages.N0 S)} (hy : y ∈ ptsQ hM hR (q := q)) {x : Site (SequenceAverages.N0 S)}
    (hx : bc S.toDomSeq x = y) (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ)
    (hν0 : ∀ z, 0 ≤ ν z) (hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → hs (μ x') ≤ ν z) (ρ : Fin 4) :
    hs (Dfw 1 U ρ (FU hM hR hq hme heM U μ) x) ≤ ∑ z ∈ ptsQ hM hR (q := q),
        Cu1 (cubeT hM hR hq hme heM) N δ α₁ (mh1 hM hR (q := q) C1) ((S.toDomSeq).sc y) *
          (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z) ∧
      hs (Dbw 1 U ρ (FU hM hR hq hme heM U μ) x) ≤ ∑ z ∈ ptsQ hM hR (q := q),
        Cu1 (cubeT hM hR hq hme heM) N δ α₁ (mh1 hM hR (q := q) C1) ((S.toDomSeq).sc y) *
          (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z) ∧
      hs (FU hM hR hq hme heM U (Dfw 1 U ρ μ) x) ≤ ∑ z ∈ ptsQ hM hR (q := q),
        Cu1 (cubeT hM hR hq hme heM) N δ α₁ (mh1 hM hR (q := q) C1) ((S.toDomSeq).sc y) *
          (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z) ∧
      hs (FU hM hR hq hme heM U (Dbw 1 U ρ μ) x) ≤ ∑ z ∈ ptsQ hM hR (q := q),
        Cu1 (cubeT hM hR hq hme heM) N δ α₁ (mh1 hM hR (q := q) C1) ((S.toDomSeq).sc y) *
          (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z) ∧
      hs (Lap 1 U (FU hM hR hq hme heM U μ) x) ≤ ∑ z ∈ ptsQ hM hR (q := q),
        Cu2 (cubeT hM hR hq hme heM) N δ α₁ (mh1 hM hR (q := q) C1) (mh2 hM hR (q := q) C1 C2) ((S.toDomSeq).sc y) *
          (Real.exp (-(7 / 8 * δ * S.dF y z)) * ν z) := by
  classical
  set T := cubeT hM hR hq hme heM
  set ΩD := cubeD (S := S) hM hR hq hme heM
  set V := cfgX (truncD T ΩD B)
  set h := hW S hM hR q
  set m1 := mh1 hM hR (q := q) C1
  set m2 := mh2 hM hR (q := q) C1 C2
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hδ := H.hδ0
  have hh1 : ∀ z, |h z| ≤ 1 := hW_abs_le hM hR hq
  have hm1 : ∀ μ' z, |h (z + unit _ μ') - h z| ≤ m1 ∧ |h (z - unit _ μ') - h z| ≤ m1 := fun μ' z =>
    hW_first hM hR hC10 hC1 q z μ'
  have hm10 : 0 ≤ m1 := (abs_nonneg _).trans (hm1 0 x).1
  have hm2 : ∀ μ', |h (x + unit _ μ') + h (x - unit _ μ') - 2 * h x| ≤ m2 := fun μ' =>
    hW_second hM hR hC10 hC1 hC20 hC2 q x μ'
  have hm20 : 0 ≤ m2 := (abs_nonneg _).trans (hm2 0)
  have hhD : ∀ z, h z ≠ 0 → z ∈ ΩD := fun z hz => hW_mem_cubeD hM hR hq hme heM hz
  have hxD : x ∈ ΩD := ptsQ_mem_cubeD hM hR hq hme heM hM3 hy hx
  have hδ' : 0 ≤ 7 / 8 * δ := by positivity
  have hL0 : (0 : ℝ) ≤ T.L := by positivity
  have hE2 : 0 ≤ Real.exp (7 / 8 * δ * (T.L + 2)) := (Real.exp_pos _).le
  have hE4 : 0 ≤ Real.exp (7 / 8 * δ * (T.L + 4)) := (Real.exp_pos _).le
  have hK1 : 0 ≤ Cu1 T N δ α₁ m1 ((S.toDomSeq).sc y) := by
    have := hcn.1; have := hcn.2; unfold Cu1; positivity
  have hCD : 0 ≤ CDel T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := by
    have hyQ : y ∈ detB S.toDomSeq := (Finset.mem_filter.1 hy).1
    have := H.lap (y := bc T.toDomSeq x) (y' := bc T.toDomSeq x) (bc_mem_detB T x) (bc_mem_detB T x)
      (mem_blk_bc T x) hxD le_rfl (lam := 0) (fun _ _ => rfl) (fun _ => by rw [RegularAverages.hs_zero'])
    have h0 := hs_nonneg (Lap 1 V (Gp' T.toDomSeq V (Wf T V) ΩD 0) x)
    have hE := Real.exp_pos (-(7 / 8 * δ * T.dF (bc T.toDomSeq x) (bc T.toDomSeq x)))
    nlinarith [this]
  have hK2 : 0 ≤ Cu2 T N δ α₁ m1 m2 ((S.toDomSeq).sc y) := by
    have := hcn.1; have := hcn.2; unfold Cu2; positivity
  -- the values which enter
  have hnear0 : ∀ z, h z ≠ 0 → ∃ w, Blocks.dinf z w ≤ 1 ∧ h w ≠ 0 := fun z hz =>
    ⟨z, by rw [dinf_self'' S z]; omega, hz⟩
  have hnearP : ∀ z, h z ≠ 0 → ∃ w, Blocks.dinf (z + unit _ ρ) w ≤ 1 ∧ h w ≠ 0 := fun z hz =>
    ⟨z, SFBounds.dinf_add_unit' S z ρ, hz⟩
  have hnearM : ∀ z, h z ≠ 0 → ∃ w, Blocks.dinf (z - unit _ ρ) w ≤ 1 ∧ h w ≠ 0 := fun z hz =>
    ⟨z, by have := SFBounds.dinf_add_unit' S (z - unit _ ρ) ρ; rwa [sub_add_cancel, Blocks.dinf_comm] at this, hz⟩
  have hlocF : ∀ l l' : Site (SequenceAverages.N0 S) → Mat, (∀ z, h z ≠ 0 → l z = l' z) →
      FL T V (Wf T V) ΩD h l = FL T V (Wf T V) ΩD h l' := fun l l' hll => by
    rw [FL_apply, FL_apply]
    congr 2
    funext z
    by_cases hz : h z = 0
    · simp only [hmul, hz, Complex.ofReal_zero, zero_smul]
    · simp only [hmul, hll z hz]
  have hgauge := fun (l : Site (SequenceAverages.N0 S) → Mat) =>
    units_i_gauge (T := T) ΩD U V u hu hGp hbond h hhD hxD l ρ
  -- the bounds in the frame
  have hone := fun (yT z : Site (SequenceAverages.N0 S)) (hyT : yT ∈ detB T.toDomSeq)
      (hz : z ∈ detB T.toDomSeq) (hxT : x ∈ Blk T.toDomSeq (T.toDomSeq.sc yT) yT)
      (l : Site (SequenceAverages.N0 S) → Mat) (Λ : ℝ) (hΛ : 0 ≤ Λ)
      (hs' : ∀ x', x' ∉ Blk T.toDomSeq (T.toDomSeq.sc z) z → l x' = 0) (hb' : ∀ x', hs (l x') ≤ Λ) =>
    units_i_one H h hh1 hm1 hyT hz hxT hΛ hs' hb' ρ
  have hdF : ∀ (yT z : Site (SequenceAverages.N0 S)) (Λ : ℝ), T.toDomSeq.sc yT = S.toDomSeq.sc y →
      Cu1 T N δ α₁ m1 (T.toDomSeq.sc yT) * Real.exp (-(7 / 8 * δ * T.dF yT z)) * Λ =
        Cu1 T N δ α₁ m1 ((S.toDomSeq).sc y) * (Real.exp (-(7 / 8 * δ * T.dF yT z)) * Λ) := fun yT z Λ hsc => by
    rw [hsc]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `D_{𝐔,ρ}F`
    have := S_level hM hR hq hme heM hM3 u hu (DfwL T U ρ ∘ₗ FU hM hR hq hme heM U) (DfwL T V ρ ∘ₗ FL T V (Wf T V) ΩD h)
      hK1 hδ' hy hx (fun μ' => by
        simp only [LinearMap.coe_comp, Function.comp_apply, DfwL_apply]; exact (hgauge μ').1)
      (fun l l' hll => by
        simp only [LinearMap.coe_comp, Function.comp_apply]
        rw [hlocF l l' fun z hz => hll z (hnear0 z hz)])
      (fun hyT hxT hsc z hz l Λ hΛ hs' hb' => by
        simp only [LinearMap.coe_comp, Function.comp_apply, DfwL_apply]
        rw [← hdF y z Λ hsc]; exact (hone y z hyT hz hxT l Λ hΛ hs' hb').1) μ ν hν0 hν
    simpa only [LinearMap.coe_comp, Function.comp_apply, DfwL_apply] using this
  · -- `D^*_{𝐔,ρ}F`
    have := S_level hM hR hq hme heM hM3 u hu (DbwL T U ρ ∘ₗ FU hM hR hq hme heM U) (DbwL T V ρ ∘ₗ FL T V (Wf T V) ΩD h)
      hK1 hδ' hy hx (fun μ' => by
        simp only [LinearMap.coe_comp, Function.comp_apply, DbwL_apply]; exact (hgauge μ').2.1)
      (fun l l' hll => by
        simp only [LinearMap.coe_comp, Function.comp_apply]
        rw [hlocF l l' fun z hz => hll z (hnear0 z hz)])
      (fun hyT hxT hsc z hz l Λ hΛ hs' hb' => by
        simp only [LinearMap.coe_comp, Function.comp_apply, DbwL_apply]
        rw [← hdF y z Λ hsc]; exact (hone y z hyT hz hxT l Λ hΛ hs' hb').2.1) μ ν hν0 hν
    simpa only [LinearMap.coe_comp, Function.comp_apply, DbwL_apply] using this
  · -- `FD_{𝐔,ρ}`
    have eU : ∀ l : Site (SequenceAverages.N0 S) → Mat, DfwL T U ρ l = Dfw 1 U ρ l := fun l => by
      funext z; exact DfwL_apply T U ρ l z
    have eV : ∀ l : Site (SequenceAverages.N0 S) → Mat, DfwL T V ρ l = Dfw 1 V ρ l := fun l => by
      funext z; exact DfwL_apply T V ρ l z
    have := S_level hM hR hq hme heM hM3 u hu (FU hM hR hq hme heM U ∘ₗ DfwL T U ρ) (FL T V (Wf T V) ΩD h ∘ₗ DfwL T V ρ)
      hK1 hδ' hy hx (fun μ' => by
        simp only [LinearMap.coe_comp, Function.comp_apply, eU, eV]; exact (hgauge μ').2.2.1)
      (fun l l' hll => by
        simp only [LinearMap.coe_comp, Function.comp_apply, eV]
        rw [hlocF (Dfw 1 V ρ l) (Dfw 1 V ρ l') fun z hz => by
          simp only [Dfw, hll z (hnear0 z hz), hll (z + unit _ ρ) (hnearP z hz)]])
      (fun hyT hxT hsc z hz l Λ hΛ hs' hb' => by
        simp only [LinearMap.coe_comp, Function.comp_apply, eV]
        rw [← hdF y z Λ hsc]; exact (hone y z hyT hz hxT l Λ hΛ hs' hb').2.2.1) μ ν hν0 hν
    simpa only [LinearMap.coe_comp, Function.comp_apply, eU] using this
  · -- `FD^*_{𝐔,ρ}`
    have eU : ∀ l : Site (SequenceAverages.N0 S) → Mat, DbwL T U ρ l = Dbw 1 U ρ l := fun l => by
      funext z; exact DbwL_apply T U ρ l z
    have eV : ∀ l : Site (SequenceAverages.N0 S) → Mat, DbwL T V ρ l = Dbw 1 V ρ l := fun l => by
      funext z; exact DbwL_apply T V ρ l z
    have := S_level hM hR hq hme heM hM3 u hu (FU hM hR hq hme heM U ∘ₗ DbwL T U ρ) (FL T V (Wf T V) ΩD h ∘ₗ DbwL T V ρ)
      hK1 hδ' hy hx (fun μ' => by
        simp only [LinearMap.coe_comp, Function.comp_apply, eU, eV]; exact (hgauge μ').2.2.2.1)
      (fun l l' hll => by
        simp only [LinearMap.coe_comp, Function.comp_apply, eV]
        rw [hlocF (Dbw 1 V ρ l) (Dbw 1 V ρ l') fun z hz => by
          simp only [Dbw, hll z (hnear0 z hz), hll (z - unit _ ρ) (hnearM z hz)]])
      (fun hyT hxT hsc z hz l Λ hΛ hs' hb' => by
        simp only [LinearMap.coe_comp, Function.comp_apply, eV]
        rw [← hdF y z Λ hsc]; exact (hone y z hyT hz hxT l Λ hΛ hs' hb').2.2.2) μ ν hν0 hν
    simpa only [LinearMap.coe_comp, Function.comp_apply, eU] using this
  · -- `Δ_𝐔F`
    have := S_level hM hR hq hme heM hM3 u hu (LapL T U ∘ₗ FU hM hR hq hme heM U) (LapL T V ∘ₗ FL T V (Wf T V) ΩD h)
      hK2 hδ' hy hx (fun μ' => by
        simp only [LinearMap.coe_comp, Function.comp_apply, LapL_apply]; exact (hgauge μ').2.2.2.2)
      (fun l l' hll => by
        simp only [LinearMap.coe_comp, Function.comp_apply]
        rw [hlocF l l' fun z hz => hll z (hnear0 z hz)])
      (fun hyT hxT hsc z hz l Λ hΛ hs' hb' => by
        simp only [LinearMap.coe_comp, Function.comp_apply, LapL_apply]
        have h1 := units_i_lap H h hh1 hyT hz hxT hxD (fun μ' => hm1 μ' x) hm2 hΛ hs' hb'
        rw [hsc] at h1
        linarith) μ ν hν0 hν
    simpa only [LinearMap.coe_comp, Function.comp_apply, LapL_apply] using this

end WalkLocal
end CoreLean

end
