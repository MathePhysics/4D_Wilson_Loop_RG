module

public import CoreLean.GB1

@[expose] public section

/-! # `lem:g-walks`: the block bound of `ℬ_{□,κ}` at a configuration with the frame data

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): "`ℬ_□ ≔ χDG'_□Q'^*χC_□χQ'`,
`(4c_Σ³L¹²B_sf², −3, ½δ)`, in `□`" by Lemma `composition`. In the operators of `gwTerms`, with the left factor `D_κ`
without `χ`, `ℬ_{□,κ} = 𝒜_{□,κ}·χC_□χQ'` (`χ² = χ`). Its bound is the composition (`BB_comp`) of the block bound of
`𝒜_{□,κ}` (`gwA_HB_frame`, `(gwAConst, 1, (7/8)δ)` in `□̃⁶`) and of `χC_□χQ'` (`gwCQ_BB`, `(2√N K_c, −4, θ)` from `□` to
`□`), at the common rate `δ_c ≤ min((7/8)δ, θ)` and with half of it kept: the spacings of neighbouring points differ by
at most `L e^{εd}`, `ε = log L/(R L^{M})` (`aB_up`, `aB_dn`), and `4ε ≤ δ_c/4` and the summation of `e^{-(δ_c/4)d}` are
hypotheses. `ℬ_{□,κ}` reads its sources on the blocks of the points of `□`, which lie in `□̃⁶` (`inC_Qd_blkI`).
* `blkI_inF_mem`, `gwCQ_reads`, `gwB`, `gwBConst`, `gwB_HB_frame`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks
  SFAnalytic CompressedInverse SequenceSymmetry SmallFieldDecay RelativeAverage Transports BlockCalc SFBox

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT))))

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ (Fine → Mat)

omit [NeZero N] in
include hD in
open scoped Classical in
/-- **The blocks of the points of `□` lie in `□̃⁶`.** -/
lemma blkI_inF_mem {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {x : Fine}
    (hx : blkI S (inF hM hR (q := q)) x ≠ 0) : x ∈ enl q 6 := by
  have hmem : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ inF hM hR (q := q) := by
    by_contra h
    apply hx
    unfold blkI
    rw [if_neg h]
  have h0 : inC hM hR (q := q) (bc S.toDomSeq x) ≠ 0 := (Finset.mem_filter.1 hmem).2
  have hbc := inC_ne hM hR h0
  have hs := sM_pos (S := S) q.1
  have heta := eta_pos (k := S.k) S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsc' : (S.toDomSeq).sc (bc S.toDomSeq x) ≤ (q.1 : ℕ) + 1 := sc_le_of_near10 hD hq (by linarith)
  have hx' : x ∈ Blk S.toDomSeq ((S.toDomSeq).sc (bc S.toDomSeq x)) (bc S.toDomSeq x) := mem_blk_bc (S := S) x
  have hdx := dist_blk_le hx'
  have hpow : (S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x) * eta S.L S.k ≤ sM S q.1 := by
    have h1 : (S.L : ℝ) ^ (S.toDomSeq).sc (bc S.toDomSeq x) ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
      pow_le_pow_right₀ (by linarith) hsc'
    have h2 : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith)
        (by intro h; rw [h, pow_zero] at hM; omega)) (by positivity)
    have e : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
      simp only [sM, sp]; push_cast; ring
    rw [e]; exact mul_le_mul_of_nonneg_right (h1.trans h2) heta.le
  have := dist_triangle (S.ef x) (S.ef (bc S.toDomSeq x)) (cubeC hM hR (q := q))
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (((6 : ℕ) : ℝ) + 1) * sM S q.1
  push_cast; linarith

open scoped Classical in
/-- **`χC_□χQ'` reads its sources on `□̃⁶`.** -/
lemma gwCQ_reads {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) (f : Fine → Mat) :
    gwCQ hme heM hD hG U q f = gwCQ hme heM hD hG U q ((sourceKind (N := N) (S := S)).rest (enl q 6) f) := by
  rw [gwCQ_apply hme heM hD hG U hq, gwCQ_apply hme heM hD hG U hq]
  have h : hmul (inC hM hR (q := q)) (Qd S U f) =
      hmul (inC hM hR (q := q)) (Qd S U ((sourceKind (N := N) (S := S)).rest (enl q 6) f)) := by
    rw [← inC_Qd_blkI hM hR U f, ← inC_Qd_blkI hM hR U ((sourceKind (N := N) (S := S)).rest (enl q 6) f)]
    congr 2
    funext x
    change ((blkI S (inF hM hR (q := q)) x : ℝ) : ℂ) • f x =
      ((blkI S (inF hM hR (q := q)) x : ℝ) : ℂ) • (if x ∈ enl q 6 then f x else 0)
    by_cases h0 : blkI S (inF hM hR (q := q)) x = 0
    · rw [h0]; simp
    · rw [if_pos (blkI_inF_mem hD hq h0)]
  rw [h]

/-- **`ℬ_{□,κ} = 𝒜_{□,κ}·χC_□χQ'`**, from sources to sources. -/
def gwB {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) (U : Config N (SequenceAverages.N0 S)) {q : Cube S hM hR}
    (hq : (toDomainsDirichlet S hM hR hD).InD q) : Op :=
  gwA hme heM hD hG κ U hq * gwCQ hme heM hD hG U q

/-- **The constant of the block bound of `ℬ_{□,κ}`**: `c L⁴ (b_A a₀)(2√N K_c) a₀³`. -/
def gwBConst (S : SeqDom) (c bA Kc : ℝ) : ℝ :=
  c * (S.L : ℝ) ^ 4 * (bA * SequenceAverages.a0 S * (Real.sqrt N * Kc * 2)) * SequenceAverages.a0 S ^ 3

open scoped Classical in
/-- **The block bound of `ℬ_{□,κ}` in `□̃⁶`**, `(gwBConst, −3, δ_c/2)`, from sources to sources, at a configuration
with the frame data. -/
theorem gwB_HB_frame {G : GaugeGroup N} (hG : G.LieInput) (κ : Fin 4) (V : Config N (SequenceAverages.N0 S))
    (hUc : ∀ μ x, V μ x ∈ G.complexified)
    (hWS2 : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (B : Fin 4 → Fine → Mat) (u : Fine → GLN) (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
      (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B) α₁
      (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))) η
      (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) δ)
    (hGp : Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq V
        (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) V)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) =
      SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) u *
        Gp' (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B))
          (Wf (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
            (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
              (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B)))
          (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) *
        SFCov.AdL0 (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) (fun x => (u x)⁻¹))
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) →
      V μ z = (cfgX (truncD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
        (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM) B)).gauge u μ z)
    {Kc θ δc c : ℝ} (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) hG (fun _ => True)
          (fun W => LogM (W : Mat)) V 1 (cubeD (S := S) hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc
          (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).dF
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b)
            (ptOfBP (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) b'))) * hs Z))
    (hδc0 : 0 ≤ δc) (hδcA : δc ≤ 7 / 8 * δ) (hδcθ : δc ≤ θ)
    (hεp : 4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * δc / 2)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * δc / 2 * dB S y z)) ≤ c) :
    HasBlockBound (sourceKind (N := N) (S := S)) sourceKind V (gwB hme heM hD hG κ V hq) (enl q 6)
      (gwBConst (N := N) S c (gwAConst (N := N) S (Real.sqrt N * Cg (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM)
          δ (Csc (cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM) N)
          (4 * N * ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^ 4) α₁) δ) Kc) (-3) (δc / 2) := by
  set T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM with hTd
  set bA := gwAConst (N := N) S (Real.sqrt N * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁) δ with hbAd
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := SequenceAverages.a0_pos S
  have hbA : 0 ≤ bA := by
    have : 0 ≤ Real.sqrt N * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ := mul_nonneg hsN hcn.2
    simp only [hbAd]; unfold gwAConst; positivity
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans
    (hsum ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩)
  -- the two factors as bounds of `lem:composition`
  have hWSi : ∀ y ∈ detB S.toDomSeq, ∀ x (Z : Mat), ‖Ad (Wf S V y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ :=
    fun y hy x Z => (hWS2 y hy x Z).2
  have hA := BB_of_HB_pt_src (gwA_HB_frame hme heM hD hG κ V hUc hWSi hq B u hu H hGp hbond)
  have hA' := BB_rate_mono (dB_nonneg S) (fun v y => nrmD_nonneg S v y)
    (fun y _ => mul_nonneg (mul_nonneg hbA (zpow_pos ha0 _).le) (zpow_pos (aB_pos S y) _).le) hδcA hA
  have hC := gwCQ_BB hme heM hD hG V hKc hθ hq (fun y hy x _ Z => hWS2 y hy x Z) hloc
  have hC' := BB_rate_mono (dB_nonneg S) (fun v y => nrmB_nonneg v y)
    (fun y _ => mul_nonneg (mul_nonneg (mul_nonneg hsN hKc) (by norm_num)) (zpow_pos (aB_pos S y) _).le) hδcθ hC
  have hcomp := BB_comp (aB_pos S) (dB_nonneg S) (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0
    (aB_up S) (aB_dn S) (fun v y => nrmB_nonneg v y) (fun v y => nrmD_nonneg S v y)
    (mul_nonneg hbA (zpow_pos ha0 _).le) (mul_nonneg (mul_nonneg hsN hKc) (by norm_num)) hδc0
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rw [show ((-4 : ℤ)).natAbs = 4 by norm_num, Nat.cast_ofNat]; exact hεp) hsum hA' hC'
  rw [show ((-4 : ℤ)).natAbs = 4 by norm_num, show (1 : ℤ) + -4 = -3 by norm_num,
    show (1 - 1 / 2 : ℝ) * δc = δc / 2 by ring] at hcomp
  -- back to a block bound
  have hconst : c * (S.L : ℝ) ^ 4 * (bA * SequenceAverages.a0 S ^ (1 : ℤ) * (Real.sqrt N * Kc * 2)) =
      gwBConst (N := N) S c bA Kc * SequenceAverages.a0 S ^ (-3 : ℤ) := by
    unfold gwBConst
    rw [zpow_one, zpow_neg, zpow_ofNat]
    field_simp
  rw [hconst] at hcomp
  have hgB : 0 ≤ gwBConst (N := N) S c bA Kc := by unfold gwBConst; positivity
  refine HB_of_BB_src_src (Xi := inF hM hR (q := q)) hgB
    (fun y hy => inC_mem_enl6 (Finset.mem_filter.1 hy).2) (fun f => ?_) ?_
  · show gwA hme heM hD hG κ V hq (gwCQ hme heM hD hG V q f) =
      gwA hme heM hD hG κ V hq (gwCQ hme heM hD hG V q ((sourceKind (N := N) (S := S)).rest (enl q 6) f))
    rw [gwCQ_reads hme heM hD hG V hq f]
  · have e : (gwB hme heM hD hG κ V hq : (Fine → Mat) → Fine → Mat) =
        (gwA hme heM hD hG κ V hq : (Fine → Mat) → Fine → Mat) ∘ (gwCQ hme heM hD hG V q) := rfl
    rw [e]
    exact hcomp

end WalkFamilies
end CoreLean

end
