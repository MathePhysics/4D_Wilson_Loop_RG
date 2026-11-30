/-
`thm:small-field` for a Dirichlet domain `Ω_D` (BALABAN_CORE.tex, `def:dirichlet-domain`): the torus theorems with the
operators of the domain (`PsD`, `GsD`, `RsD`, `DeltaAD`, the block inverse on `𝐁_D`), the scalar hypotheses with the
domain `Ω_D`, and `Ω_1 ⊂ Ω_D⁻` (`hwide`); the proofs are those of the torus with the bridges `ops_bridge_dir` and
`vecHyp_dir`.
-/
import CoreLean.SFDirichletExist
import CoreLean.SFDirichletTorus3
import CoreLean.SFL2DualG
import CoreLean.SFL2DualGB

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open AxialStraightLattice Blocks BoxGeometry CompressedInverse ConcretePairing Lattices PartitionUnity RegularAverages SFBox SFBox.SeqDomBox SFLocal SeqDom SequenceOperators SmallFieldBlocks SmallFieldCoercivity SmallFieldDecay

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
set_option hygiene false in
local notation "NF" => SequenceAverages.N0 S
set_option hygiene false in
local notation "RMS" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
set_option hygiene false in
local notation "jj" => (S.toDomSeq).sc
set_option quotPrecheck false in
set_option hygiene false in
local notation "ζp" => (S.toDomSeq).zeta

set_option maxHeartbeats 3200000 in
/-- **(vi), the second group, `‖hG∇^*∇^*K‖₂`, at the concrete operator `G`**: for `K = (K_{κν})` supported in
`Δ(y')` and `h` supported in `Δ(y)`, `‖hGΣ_{κ,ν}D^*_κD^*_νK_{κν}‖₂ ≤ ‖h‖_∞K₂^{L²}e^{-(7/8)δ₁d(y, y')}‖K‖₂`, the
differences at the spacing `a₀` acting on the components. -/
theorem Gs_l2_dual_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z))
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)))))
    (hT : Function.Bijective (kerLin (kerT S (Subtype.val : BD S ΩD → Site NF) X (Wf S (cfgX X)) ΩD)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
    {K : Fin 4 → Fin 4 → Fin 4 → Site NF → Mat}
    (hKs : ∀ κ ν μ x, x ∉ Blk S.toDomSeq (jj y') y' → K κ ν μ x = 0) :
    √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        ΩD ha (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
          (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (K κ ν μ))) μ x) ≤
      Hh * (K2L S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have ha0 := SequenceAverages.a0_pos S
  set U := cfgX (N := N) X
  set Gc := GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 ΩD ha
  set F : Form1 N NF := fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dbw a U κ (Dbw a U ν (K κ ν μ))
  set u := Gc F
  set w : Form1 N NF := fun μ x => ((h x : ℝ) : ℂ) • u μ x
  set fs : Form1 N NF := fun μ x => ((h x : ℝ) : ℂ) • (w μ x)ᴴ
  set Kc := K2L S δ₁ (CsV S N δ0 α₁ c) CN
  set E7 := Real.exp (-(7 / 8 * δ₁ * S.dF y y'))
  set Λ := √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)
  have hK0 : 0 ≤ Kc := by
    unfold Kc K2L Kdd K2b
    have := V.CsV_ge_one; have := V.hCN
    have : 0 ≤ CF S δ₁ := by
      unfold CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
      positivity
    positivity
  have hΛ : 0 ≤ Λ := Real.sqrt_nonneg _
  -- the left side is `‖w‖₂`
  have hnsm : ∀ (t : ℝ) (v : Fin 4 → Mat), (nsq fun μ => ((t : ℝ) : ℂ) • v μ) = t ^ 2 * nsq v := fun t v => by
    unfold nsq; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hLHS : ∑ x, h x ^ 2 * (nsq fun μ => u μ x) = ∑ x, nsq fun μ => w μ x :=
    Finset.sum_congr rfl fun x _ => (hnsm (h x) (fun μ => u μ x)).symm
  rw [hLHS]
  set W2 := ∑ x, nsq fun μ => w μ x
  have hW0 : 0 ≤ W2 := Finset.sum_nonneg fun _ _ => nsq_nonneg _
  -- `a₀⁴‖w‖₂² = Re⟨hw^*, u⟩`
  have hW2 : SequenceAverages.a0 S ^ 4 * W2 = (pairForm1 a fs u).re := by
    rw [pairForm1_apply', Complex.re_sum]
    simp only [wpair_apply, Complex.re_sum]
    simp only [W2, nsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [fs, w, hs2]
    rw [Matrix.smul_mul, Matrix.mul_smul, show a ^ 4 = ((SequenceAverages.a0 S ^ 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  -- the symmetry of `G` and the adjoints
  have hsym : pairForm1 a fs u = ∑ κ : Fin 4, ∑ ν : Fin 4,
      pairForm1 a (fun μ => Dfw a U ν (Dfw a U κ (Gc fs μ))) (fun μ => K κ ν μ) := by
    have hs := Gs_symm_of_dir S hG X ΩD hUc hW hK hT hU fs F
    rw [show pairForm1 a fs u = pairForm1 a (Gc fs) F from hs.symm]
    have hF : F = ∑ κ : Fin 4, ∑ ν : Fin 4, (fun μ => Dbw a U κ (Dbw a U ν (K κ ν μ))) := by
      funext μ x; simp only [F, Finset.sum_apply]
    rw [hF, map_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    exact pairForm1_DbwDbw S a U κ ν (Gc fs) (fun μ => K κ ν μ)
  -- the second differences of `G(hw^*)` on `Δ(y')`
  set Dv : Fin 4 → Fin 4 → Form1 N NF := fun κ ν μ => Dfw a U ν (Dfw a U κ (Gc fs μ))
  set χ : Site NF → ℝ := fun x => if x ∈ Blk S.toDomSeq (jj y') y' then 1 else 0
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x => by simp only [χ]; split_ifs <;> norm_num
  have hχs : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → χ x = 0 := fun x hx => by simp only [χ, hx, ite_false]
  have hfs0 : ∀ μ x, x ∉ Blk S.toDomSeq (jj y) y → fs μ x = 0 := fun μ x hx => by
    simp only [fs, hhs x hx]; simp
  have hD0 : fs + DsU S X 0 = fs := by
    funext μ x
    have hAd : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, Ad W (0 : Mat) = 0 := fun W => by
      simpa using Ad_smul W (0 : ℂ) (0 : Mat)
    simp [DsU, Dbw, hAd]
  have b := Gs_l2_second_of_dir S V hU ha hGs hy' hy (J := fs) (fun k x hx => hfs0 k x hx) zero_le_one hχs hχ1
  rw [hD0, S.dF_comm y' y, one_mul] at b
  -- `‖hw^*‖₂ ≤ ‖h‖_∞‖w‖₂`
  have hfsW : √(∑ x, nsq fun μ => fs μ x) ≤ Hh * √W2 := by
    rw [← Real.sqrt_sq hHh, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [fs]
    rw [hnsm]
    have hc : (nsq fun μ => (w μ x)ᴴ) = nsq fun μ => w μ x := by simp only [nsq, hs2_conjTranspose]
    rw [hc]
    have h2 : h x ^ 2 ≤ Hh ^ 2 := by
      have := hhb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact mul_le_mul_of_nonneg_right h2 (nsq_nonneg _)
  -- the Cauchy–Schwarz step
  have hcs := cs3 S (fun κ ν x => χ x * √(nsq fun μ => Dv κ ν μ x)) (fun κ ν x => √(nsq fun μ => K κ ν μ x))
  have e1 : ∀ κ ν, ∑ μ : Fin 4, ∑ x, hs (Dv κ ν μ x) * hs (K κ ν μ x) ≤
      ∑ x, (χ x * √(nsq fun μ => Dv κ ν μ x)) * √(nsq fun μ => K κ ν μ x) := fun κ ν => by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ Blk S.toDomSeq (jj y') y'
    · simp only [χ, hx, ite_true, one_mul]; exact sum_hs_mul_le _ _
    · have hK0' : ∀ μ, K κ ν μ x = 0 := fun μ => hKs κ ν μ x hx
      simp only [hK0']
      have hz : hs (0 : Mat) = 0 := by simp [hs, hs2, ntr]
      simp only [hz, mul_zero, Finset.sum_const_zero]
      positivity
  have e2 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, (χ x * √(nsq fun μ => Dv κ ν μ x)) ^ 2 =
      ∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw a U κ (Dfw a U ν (Gc fs k)) x := by
    have step1 : ∀ κ ν, ∑ x, (χ x * √(nsq fun μ => Dv κ ν μ x)) ^ 2 = ∑ x, χ x ^ 2 * nsq (fun μ => Dv κ ν μ x) :=
      fun κ ν => Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (nsq_nonneg _)]
    simp only [step1]
    rw [Finset.sum_comm (f := fun κ ν => ∑ x, χ x ^ 2 * nsq (fun μ => Dv κ ν μ x))]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun x κ => ∑ ν : Fin 4, χ x ^ 2 * nsq fun k => Dfw a U κ (Dfw a U ν (Gc fs k)) x)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm (f := fun κ x => χ x ^ 2 * nsq (fun μ => Dv κ a' μ x))]
  have e3 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, (√(nsq fun μ => K κ ν μ x)) ^ 2 =
      ∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x := by
    simp only [Real.sq_sqrt (nsq_nonneg _)]
    rw [Finset.sum_congr rfl fun κ _ => Finset.sum_comm (f := fun ν x => nsq fun μ => K κ ν μ x)]
    rw [Finset.sum_comm (f := fun κ x => ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)]
  rw [e2, e3] at hcs
  have hb' : √(∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw a U κ (Dfw a U ν (Gc fs k)) x) ≤
      Kc * E7 * (Hh * √W2) := b.trans (mul_le_mul_of_nonneg_left hfsW (by positivity))
  have ha4 : 0 < SequenceAverages.a0 S ^ 4 := by positivity
  have hmain : SequenceAverages.a0 S ^ 4 * W2 ≤ SequenceAverages.a0 S ^ 4 * (Kc * E7 * Hh * Λ * √W2) := by
    rw [hW2]
    refine (Complex.re_le_norm _).trans ?_
    rw [hsym]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => norm_pairForm1_le S _ _).trans ?_
    simp only [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ha4.le
    refine (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => e1 κ ν).trans (hcs.trans ?_)
    calc √(∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw a U κ (Dfw a U ν (Gc fs k)) x) * Λ
        ≤ Kc * E7 * (Hh * √W2) * Λ := mul_le_mul_of_nonneg_right hb' hΛ
      _ = _ := by ring
  have hmain' : W2 ≤ Kc * E7 * Hh * Λ * √W2 := le_of_mul_le_mul_left hmain ha4
  have hsq := Real.sq_sqrt hW0
  have hs0 := Real.sqrt_nonneg W2
  have hR : 0 ≤ Kc * E7 * Hh * Λ := by positivity
  have : √W2 ≤ Kc * E7 * Hh * Λ := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon (lt_of_le_of_lt hR hcon)]
  calc √W2 ≤ Kc * E7 * Hh * Λ := this
    _ = Hh * (Kc * E7 * Λ) := by ring


set_option maxHeartbeats 3200000 in
/-- **(vi), the interchanged form `‖hG∇∇^*K‖₂` at the concrete operator `G`**: for `K = (K_{κν})` supported in
`Δ(y')` and `h` supported in `Δ(y)`, by duality from `Gs_l2_second_bw_of_dir` with `y` and `y'` exchanged. -/
theorem Gs_l2_dual_fwbw_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z))
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)))))
    (hT : Function.Bijective (kerLin (kerT S (Subtype.val : BD S ΩD → Site NF) X (Wf S (cfgX X)) ΩD)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
    {K : Fin 4 → Fin 4 → Fin 4 → Site NF → Mat}
    (hKs : ∀ κ ν μ x, x ∉ Blk S.toDomSeq (jj y') y' → K κ ν μ x = 0) :
    √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        ΩD ha (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
          (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (K κ ν μ))) μ x) ≤
      Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have ha0 := SequenceAverages.a0_pos S
  set U := cfgX (N := N) X
  set Gc := GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 ΩD ha
  set F : Form1 N NF := fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw a U κ (Dbw a U ν (K κ ν μ))
  set u := Gc F
  set w : Form1 N NF := fun μ x => ((h x : ℝ) : ℂ) • u μ x
  set fs : Form1 N NF := fun μ x => ((h x : ℝ) : ℂ) • (w μ x)ᴴ
  set Kc := K2Lb S δ₁ (CsV S N δ0 α₁ c) CN
  set E7 := Real.exp (-(7 / 8 * δ₁ * S.dF y y'))
  set Λ := √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)
  have hK0 : 0 ≤ Kc := by
    unfold Kc K2Lb KddSh K2b
    have : (0 : ℝ) ≤ S.L := by positivity
    have := V.CsV_ge_one; have := V.hCN
    have : 0 ≤ CF S δ₁ := by
      unfold CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
      positivity
    positivity
  have hΛ : 0 ≤ Λ := Real.sqrt_nonneg _
  -- the left side is `‖w‖₂`
  have hnsm : ∀ (t : ℝ) (v : Fin 4 → Mat), (nsq fun μ => ((t : ℝ) : ℂ) • v μ) = t ^ 2 * nsq v := fun t v => by
    unfold nsq; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hLHS : ∑ x, h x ^ 2 * (nsq fun μ => u μ x) = ∑ x, nsq fun μ => w μ x :=
    Finset.sum_congr rfl fun x _ => (hnsm (h x) (fun μ => u μ x)).symm
  rw [hLHS]
  set W2 := ∑ x, nsq fun μ => w μ x
  have hW0 : 0 ≤ W2 := Finset.sum_nonneg fun _ _ => nsq_nonneg _
  -- `a₀⁴‖w‖₂² = Re⟨hw^*, u⟩`
  have hW2 : SequenceAverages.a0 S ^ 4 * W2 = (pairForm1 a fs u).re := by
    rw [pairForm1_apply', Complex.re_sum]
    simp only [wpair_apply, Complex.re_sum]
    simp only [W2, nsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [fs, w, hs2]
    rw [Matrix.smul_mul, Matrix.mul_smul, show a ^ 4 = ((SequenceAverages.a0 S ^ 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  -- the symmetry of `G` and the adjoints
  have hsym : pairForm1 a fs u = ∑ κ : Fin 4, ∑ ν : Fin 4,
      pairForm1 a (fun μ => Dfw a U ν (Dbw a U κ (Gc fs μ))) (fun μ => K κ ν μ) := by
    have hs := Gs_symm_of_dir S hG X ΩD hUc hW hK hT hU fs F
    rw [show pairForm1 a fs u = pairForm1 a (Gc fs) F from hs.symm]
    have hF : F = ∑ κ : Fin 4, ∑ ν : Fin 4, (fun μ => Dfw a U κ (Dbw a U ν (K κ ν μ))) := by
      funext μ x; simp only [F, Finset.sum_apply]
    rw [hF, map_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    exact pairForm1_adj_fb S a U κ ν (Gc fs) (fun μ => K κ ν μ)
  -- the second differences of `G(hw^*)` on `Δ(y')`
  set Dv : Fin 4 → Fin 4 → Form1 N NF := fun κ ν μ => Dfw a U ν (Dbw a U κ (Gc fs μ))
  set χ : Site NF → ℝ := fun x => if x ∈ Blk S.toDomSeq (jj y') y' then 1 else 0
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x => by simp only [χ]; split_ifs <;> norm_num
  have hχs : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → χ x = 0 := fun x hx => by simp only [χ, hx, ite_false]
  have hfs0 : ∀ μ x, x ∉ Blk S.toDomSeq (jj y) y → fs μ x = 0 := fun μ x hx => by
    simp only [fs, hhs x hx]; simp
  have hD0 : fs + DsU S X 0 = fs := by
    funext μ x
    have hAd : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, Ad W (0 : Mat) = 0 := fun W => by
      simpa using Ad_smul W (0 : ℂ) (0 : Mat)
    simp [DsU, Dbw, hAd]
  have b := (Gs_l2_second_bw_of_dir S V hU ha hGs hy' hy (J := fs) (fun k x hx => hfs0 k x hx) zero_le_one hχs hχ1).2.1
  rw [hD0, S.dF_comm y' y, one_mul] at b
  -- `‖hw^*‖₂ ≤ ‖h‖_∞‖w‖₂`
  have hfsW : √(∑ x, nsq fun μ => fs μ x) ≤ Hh * √W2 := by
    rw [← Real.sqrt_sq hHh, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [fs]
    rw [hnsm]
    have hc : (nsq fun μ => (w μ x)ᴴ) = nsq fun μ => w μ x := by simp only [nsq, hs2_conjTranspose]
    rw [hc]
    have h2 : h x ^ 2 ≤ Hh ^ 2 := by
      have := hhb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact mul_le_mul_of_nonneg_right h2 (nsq_nonneg _)
  -- the Cauchy–Schwarz step
  have hcs := cs3 S (fun κ ν x => χ x * √(nsq fun μ => Dv κ ν μ x)) (fun κ ν x => √(nsq fun μ => K κ ν μ x))
  have e1 : ∀ κ ν, ∑ μ : Fin 4, ∑ x, hs (Dv κ ν μ x) * hs (K κ ν μ x) ≤
      ∑ x, (χ x * √(nsq fun μ => Dv κ ν μ x)) * √(nsq fun μ => K κ ν μ x) := fun κ ν => by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ Blk S.toDomSeq (jj y') y'
    · simp only [χ, hx, ite_true, one_mul]; exact sum_hs_mul_le _ _
    · have hK0' : ∀ μ, K κ ν μ x = 0 := fun μ => hKs κ ν μ x hx
      simp only [hK0']
      have hz : hs (0 : Mat) = 0 := by simp [hs, hs2, ntr]
      simp only [hz, mul_zero, Finset.sum_const_zero]
      positivity
  have e2 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, (χ x * √(nsq fun μ => Dv κ ν μ x)) ^ 2 =
      ∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw a U κ (Dbw a U ν (Gc fs k)) x := by
    have step1 : ∀ κ ν, ∑ x, (χ x * √(nsq fun μ => Dv κ ν μ x)) ^ 2 = ∑ x, χ x ^ 2 * nsq (fun μ => Dv κ ν μ x) :=
      fun κ ν => Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (nsq_nonneg _)]
    simp only [step1]
    rw [Finset.sum_comm (f := fun κ ν => ∑ x, χ x ^ 2 * nsq (fun μ => Dv κ ν μ x))]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun x κ => ∑ ν : Fin 4, χ x ^ 2 * nsq fun k => Dfw a U κ (Dbw a U ν (Gc fs k)) x)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm (f := fun κ x => χ x ^ 2 * nsq (fun μ => Dv κ a' μ x))]
  have e3 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, (√(nsq fun μ => K κ ν μ x)) ^ 2 =
      ∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x := by
    simp only [Real.sq_sqrt (nsq_nonneg _)]
    rw [Finset.sum_congr rfl fun κ _ => Finset.sum_comm (f := fun ν x => nsq fun μ => K κ ν μ x)]
    rw [Finset.sum_comm (f := fun κ x => ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)]
  rw [e2, e3] at hcs
  have hb' : √(∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw a U κ (Dbw a U ν (Gc fs k)) x) ≤
      Kc * E7 * (Hh * √W2) := b.trans (mul_le_mul_of_nonneg_left hfsW (by positivity))
  have ha4 : 0 < SequenceAverages.a0 S ^ 4 := by positivity
  have hmain : SequenceAverages.a0 S ^ 4 * W2 ≤ SequenceAverages.a0 S ^ 4 * (Kc * E7 * Hh * Λ * √W2) := by
    rw [hW2]
    refine (Complex.re_le_norm _).trans ?_
    rw [hsym]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => norm_pairForm1_le S _ _).trans ?_
    simp only [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ha4.le
    refine (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => e1 κ ν).trans (hcs.trans ?_)
    calc √(∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dfw a U κ (Dbw a U ν (Gc fs k)) x) * Λ
        ≤ Kc * E7 * (Hh * √W2) * Λ := mul_le_mul_of_nonneg_right hb' hΛ
      _ = _ := by ring
  have hmain' : W2 ≤ Kc * E7 * Hh * Λ * √W2 := le_of_mul_le_mul_left hmain ha4
  have hsq := Real.sq_sqrt hW0
  have hs0 := Real.sqrt_nonneg W2
  have hR : 0 ≤ Kc * E7 * Hh * Λ := by positivity
  have : √W2 ≤ Kc * E7 * Hh * Λ := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon (lt_of_le_of_lt hR hcon)]
  calc √W2 ≤ Kc * E7 * Hh * Λ := this
    _ = Hh * (Kc * E7 * Λ) := by ring



set_option maxHeartbeats 3200000 in
/-- **(vi), the interchanged form `‖hG∇∇K‖₂` at the concrete operator `G`**: for `K = (K_{κν})` supported in
`Δ(y')` and `h` supported in `Δ(y)`, by duality from `Gs_l2_second_bw_of_dir` with `y` and `y'` exchanged. -/
theorem Gs_l2_dual_fwfw_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z))
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)))))
    (hT : Function.Bijective (kerLin (kerT S (Subtype.val : BD S ΩD → Site NF) X (Wf S (cfgX X)) ΩD)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
    {K : Fin 4 → Fin 4 → Fin 4 → Site NF → Mat}
    (hKs : ∀ κ ν μ x, x ∉ Blk S.toDomSeq (jj y') y' → K κ ν μ x = 0) :
    √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        ΩD ha (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
          (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (K κ ν μ))) μ x) ≤
      Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have ha0 := SequenceAverages.a0_pos S
  set U := cfgX (N := N) X
  set Gc := GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 ΩD ha
  set F : Form1 N NF := fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dfw a U κ (Dfw a U ν (K κ ν μ))
  set u := Gc F
  set w : Form1 N NF := fun μ x => ((h x : ℝ) : ℂ) • u μ x
  set fs : Form1 N NF := fun μ x => ((h x : ℝ) : ℂ) • (w μ x)ᴴ
  set Kc := K2Lb S δ₁ (CsV S N δ0 α₁ c) CN
  set E7 := Real.exp (-(7 / 8 * δ₁ * S.dF y y'))
  set Λ := √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)
  have hK0 : 0 ≤ Kc := by
    unfold Kc K2Lb KddSh K2b
    have : (0 : ℝ) ≤ S.L := by positivity
    have := V.CsV_ge_one; have := V.hCN
    have : 0 ≤ CF S δ₁ := by
      unfold CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
      positivity
    positivity
  have hΛ : 0 ≤ Λ := Real.sqrt_nonneg _
  -- the left side is `‖w‖₂`
  have hnsm : ∀ (t : ℝ) (v : Fin 4 → Mat), (nsq fun μ => ((t : ℝ) : ℂ) • v μ) = t ^ 2 * nsq v := fun t v => by
    unfold nsq; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hLHS : ∑ x, h x ^ 2 * (nsq fun μ => u μ x) = ∑ x, nsq fun μ => w μ x :=
    Finset.sum_congr rfl fun x _ => (hnsm (h x) (fun μ => u μ x)).symm
  rw [hLHS]
  set W2 := ∑ x, nsq fun μ => w μ x
  have hW0 : 0 ≤ W2 := Finset.sum_nonneg fun _ _ => nsq_nonneg _
  -- `a₀⁴‖w‖₂² = Re⟨hw^*, u⟩`
  have hW2 : SequenceAverages.a0 S ^ 4 * W2 = (pairForm1 a fs u).re := by
    rw [pairForm1_apply', Complex.re_sum]
    simp only [wpair_apply, Complex.re_sum]
    simp only [W2, nsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [fs, w, hs2]
    rw [Matrix.smul_mul, Matrix.mul_smul, show a ^ 4 = ((SequenceAverages.a0 S ^ 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  -- the symmetry of `G` and the adjoints
  have hsym : pairForm1 a fs u = ∑ κ : Fin 4, ∑ ν : Fin 4,
      pairForm1 a (fun μ => Dbw a U ν (Dbw a U κ (Gc fs μ))) (fun μ => K κ ν μ) := by
    have hs := Gs_symm_of_dir S hG X ΩD hUc hW hK hT hU fs F
    rw [show pairForm1 a fs u = pairForm1 a (Gc fs) F from hs.symm]
    have hF : F = ∑ κ : Fin 4, ∑ ν : Fin 4, (fun μ => Dfw a U κ (Dfw a U ν (K κ ν μ))) := by
      funext μ x; simp only [F, Finset.sum_apply]
    rw [hF, map_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    exact pairForm1_adj_ff S a U κ ν (Gc fs) (fun μ => K κ ν μ)
  -- the second differences of `G(hw^*)` on `Δ(y')`
  set Dv : Fin 4 → Fin 4 → Form1 N NF := fun κ ν μ => Dbw a U ν (Dbw a U κ (Gc fs μ))
  set χ : Site NF → ℝ := fun x => if x ∈ Blk S.toDomSeq (jj y') y' then 1 else 0
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x => by simp only [χ]; split_ifs <;> norm_num
  have hχs : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → χ x = 0 := fun x hx => by simp only [χ, hx, ite_false]
  have hfs0 : ∀ μ x, x ∉ Blk S.toDomSeq (jj y) y → fs μ x = 0 := fun μ x hx => by
    simp only [fs, hhs x hx]; simp
  have hD0 : fs + DsU S X 0 = fs := by
    funext μ x
    have hAd : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, Ad W (0 : Mat) = 0 := fun W => by
      simpa using Ad_smul W (0 : ℂ) (0 : Mat)
    simp [DsU, Dbw, hAd]
  have b := (Gs_l2_second_bw_of_dir S V hU ha hGs hy' hy (J := fs) (fun k x hx => hfs0 k x hx) zero_le_one hχs hχ1).2.2
  rw [hD0, S.dF_comm y' y, one_mul] at b
  -- `‖hw^*‖₂ ≤ ‖h‖_∞‖w‖₂`
  have hfsW : √(∑ x, nsq fun μ => fs μ x) ≤ Hh * √W2 := by
    rw [← Real.sqrt_sq hHh, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [fs]
    rw [hnsm]
    have hc : (nsq fun μ => (w μ x)ᴴ) = nsq fun μ => w μ x := by simp only [nsq, hs2_conjTranspose]
    rw [hc]
    have h2 : h x ^ 2 ≤ Hh ^ 2 := by
      have := hhb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact mul_le_mul_of_nonneg_right h2 (nsq_nonneg _)
  -- the Cauchy–Schwarz step
  have hcs := cs3 S (fun κ ν x => χ x * √(nsq fun μ => Dv κ ν μ x)) (fun κ ν x => √(nsq fun μ => K κ ν μ x))
  have e1 : ∀ κ ν, ∑ μ : Fin 4, ∑ x, hs (Dv κ ν μ x) * hs (K κ ν μ x) ≤
      ∑ x, (χ x * √(nsq fun μ => Dv κ ν μ x)) * √(nsq fun μ => K κ ν μ x) := fun κ ν => by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ Blk S.toDomSeq (jj y') y'
    · simp only [χ, hx, ite_true, one_mul]; exact sum_hs_mul_le _ _
    · have hK0' : ∀ μ, K κ ν μ x = 0 := fun μ => hKs κ ν μ x hx
      simp only [hK0']
      have hz : hs (0 : Mat) = 0 := by simp [hs, hs2, ntr]
      simp only [hz, mul_zero, Finset.sum_const_zero]
      positivity
  have e2 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, (χ x * √(nsq fun μ => Dv κ ν μ x)) ^ 2 =
      ∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw a U κ (Dbw a U ν (Gc fs k)) x := by
    have step1 : ∀ κ ν, ∑ x, (χ x * √(nsq fun μ => Dv κ ν μ x)) ^ 2 = ∑ x, χ x ^ 2 * nsq (fun μ => Dv κ ν μ x) :=
      fun κ ν => Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (nsq_nonneg _)]
    simp only [step1]
    rw [Finset.sum_comm (f := fun κ ν => ∑ x, χ x ^ 2 * nsq (fun μ => Dv κ ν μ x))]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun x κ => ∑ ν : Fin 4, χ x ^ 2 * nsq fun k => Dbw a U κ (Dbw a U ν (Gc fs k)) x)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm (f := fun κ x => χ x ^ 2 * nsq (fun μ => Dv κ a' μ x))]
  have e3 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, (√(nsq fun μ => K κ ν μ x)) ^ 2 =
      ∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x := by
    simp only [Real.sq_sqrt (nsq_nonneg _)]
    rw [Finset.sum_congr rfl fun κ _ => Finset.sum_comm (f := fun ν x => nsq fun μ => K κ ν μ x)]
    rw [Finset.sum_comm (f := fun κ x => ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)]
  rw [e2, e3] at hcs
  have hb' : √(∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw a U κ (Dbw a U ν (Gc fs k)) x) ≤
      Kc * E7 * (Hh * √W2) := b.trans (mul_le_mul_of_nonneg_left hfsW (by positivity))
  have ha4 : 0 < SequenceAverages.a0 S ^ 4 := by positivity
  have hmain : SequenceAverages.a0 S ^ 4 * W2 ≤ SequenceAverages.a0 S ^ 4 * (Kc * E7 * Hh * Λ * √W2) := by
    rw [hW2]
    refine (Complex.re_le_norm _).trans ?_
    rw [hsym]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => norm_pairForm1_le S _ _).trans ?_
    simp only [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ha4.le
    refine (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => e1 κ ν).trans (hcs.trans ?_)
    calc √(∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw a U κ (Dbw a U ν (Gc fs k)) x) * Λ
        ≤ Kc * E7 * (Hh * √W2) * Λ := mul_le_mul_of_nonneg_right hb' hΛ
      _ = _ := by ring
  have hmain' : W2 ≤ Kc * E7 * Hh * Λ * √W2 := le_of_mul_le_mul_left hmain ha4
  have hsq := Real.sq_sqrt hW0
  have hs0 := Real.sqrt_nonneg W2
  have hR : 0 ≤ Kc * E7 * Hh * Λ := by positivity
  have : √W2 ≤ Kc * E7 * Hh * Λ := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon (lt_of_le_of_lt hR hcon)]
  calc √W2 ≤ Kc * E7 * Hh * Λ := this
    _ = Hh * (Kc * E7 * Λ) := by ring



set_option maxHeartbeats 3200000 in
/-- **(vi), the interchanged form `‖hG∇^*∇K‖₂` at the concrete operator `G`**: for `K = (K_{κν})` supported in
`Δ(y')` and `h` supported in `Δ(y)`, by duality from `Gs_l2_second_bw_of_dir` with `y` and `y'` exchanged. -/
theorem Gs_l2_dual_bwfw_of_dir [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {X : Fin 4 → Site NF → Mat}
    {α₁ η δ0 δ₁ c CN : ℝ} {ΩD : Set (Site NF)} (V : VecHypD S hG X (Wf S (cfgX X)) (QOpc S X) ΩD α₁ η δ0 δ₁ c CN)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X))))
    (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hGs : GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha =
      ((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2) • cinv (SequenceOperators.piF1 hG ΩD) (TUD S hG X (Wf S (cfgX X)) ΩD (QOpc S X)))
    (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z))
    (hK : IsUnit (ckern (piD ΩD) (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)))))
    (hT : Function.Bijective (kerLin (kerT S (Subtype.val : BD S ΩD → Site NF) X (Wf S (cfgX X)) ΩD)))
    {y y' : Site NF} (hy : y ∈ detB S.toDomSeq) (hy' : y' ∈ detB S.toDomSeq)
    {h : Site NF → ℝ} {Hh : ℝ} (hHh : 0 ≤ Hh)
    (hhs : ∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) (hhb : ∀ x, |h x| ≤ Hh)
    {K : Fin 4 → Fin 4 → Fin 4 → Site NF → Mat}
    (hKs : ∀ κ ν μ x, x ∉ Blk S.toDomSeq (jj y') y' → K κ ν μ x = 0) :
    √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        ΩD ha (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
          (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (K κ ν μ))) μ x) ≤
      Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ c) CN * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
        √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have ha0 := SequenceAverages.a0_pos S
  set U := cfgX (N := N) X
  set Gc := GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 ΩD ha
  set F : Form1 N NF := fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4, Dbw a U κ (Dfw a U ν (K κ ν μ))
  set u := Gc F
  set w : Form1 N NF := fun μ x => ((h x : ℝ) : ℂ) • u μ x
  set fs : Form1 N NF := fun μ x => ((h x : ℝ) : ℂ) • (w μ x)ᴴ
  set Kc := K2Lb S δ₁ (CsV S N δ0 α₁ c) CN
  set E7 := Real.exp (-(7 / 8 * δ₁ * S.dF y y'))
  set Λ := √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)
  have hK0 : 0 ≤ Kc := by
    unfold Kc K2Lb KddSh K2b
    have : (0 : ℝ) ≤ S.L := by positivity
    have := V.CsV_ge_one; have := V.hCN
    have : 0 ≤ CF S δ₁ := by
      unfold CF; have : 0 ≤ (S.toContSeq).c1 (1 / 2) δ₁ := by unfold Summation.ContSeq.c1; positivity
      positivity
    positivity
  have hΛ : 0 ≤ Λ := Real.sqrt_nonneg _
  -- the left side is `‖w‖₂`
  have hnsm : ∀ (t : ℝ) (v : Fin 4 → Mat), (nsq fun μ => ((t : ℝ) : ℂ) • v μ) = t ^ 2 * nsq v := fun t v => by
    unfold nsq; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [RegularAverages.hs2_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hLHS : ∑ x, h x ^ 2 * (nsq fun μ => u μ x) = ∑ x, nsq fun μ => w μ x :=
    Finset.sum_congr rfl fun x _ => (hnsm (h x) (fun μ => u μ x)).symm
  rw [hLHS]
  set W2 := ∑ x, nsq fun μ => w μ x
  have hW0 : 0 ≤ W2 := Finset.sum_nonneg fun _ _ => nsq_nonneg _
  -- `a₀⁴‖w‖₂² = Re⟨hw^*, u⟩`
  have hW2 : SequenceAverages.a0 S ^ 4 * W2 = (pairForm1 a fs u).re := by
    rw [pairForm1_apply', Complex.re_sum]
    simp only [wpair_apply, Complex.re_sum]
    simp only [W2, nsq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun x _ => ?_
    simp only [fs, w, hs2]
    rw [Matrix.smul_mul, Matrix.mul_smul, show a ^ 4 = ((SequenceAverages.a0 S ^ 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  -- the symmetry of `G` and the adjoints
  have hsym : pairForm1 a fs u = ∑ κ : Fin 4, ∑ ν : Fin 4,
      pairForm1 a (fun μ => Dbw a U ν (Dfw a U κ (Gc fs μ))) (fun μ => K κ ν μ) := by
    have hs := Gs_symm_of_dir S hG X ΩD hUc hW hK hT hU fs F
    rw [show pairForm1 a fs u = pairForm1 a (Gc fs) F from hs.symm]
    have hF : F = ∑ κ : Fin 4, ∑ ν : Fin 4, (fun μ => Dbw a U κ (Dfw a U ν (K κ ν μ))) := by
      funext μ x; simp only [F, Finset.sum_apply]
    rw [hF, map_sum]
    refine Finset.sum_congr rfl fun κ _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    exact pairForm1_adj_bf S a U κ ν (Gc fs) (fun μ => K κ ν μ)
  -- the second differences of `G(hw^*)` on `Δ(y')`
  set Dv : Fin 4 → Fin 4 → Form1 N NF := fun κ ν μ => Dbw a U ν (Dfw a U κ (Gc fs μ))
  set χ : Site NF → ℝ := fun x => if x ∈ Blk S.toDomSeq (jj y') y' then 1 else 0
  have hχ1 : ∀ x, |χ x| ≤ 1 := fun x => by simp only [χ]; split_ifs <;> norm_num
  have hχs : ∀ x, x ∉ Blk S.toDomSeq (jj y') y' → χ x = 0 := fun x hx => by simp only [χ, hx, ite_false]
  have hfs0 : ∀ μ x, x ∉ Blk S.toDomSeq (jj y) y → fs μ x = 0 := fun μ x hx => by
    simp only [fs, hhs x hx]; simp
  have hD0 : fs + DsU S X 0 = fs := by
    funext μ x
    have hAd : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, Ad W (0 : Mat) = 0 := fun W => by
      simpa using Ad_smul W (0 : ℂ) (0 : Mat)
    simp [DsU, Dbw, hAd]
  have b := (Gs_l2_second_bw_of_dir S V hU ha hGs hy' hy (J := fs) (fun k x hx => hfs0 k x hx) zero_le_one hχs hχ1).1
  rw [hD0, S.dF_comm y' y, one_mul] at b
  -- `‖hw^*‖₂ ≤ ‖h‖_∞‖w‖₂`
  have hfsW : √(∑ x, nsq fun μ => fs μ x) ≤ Hh * √W2 := by
    rw [← Real.sqrt_sq hHh, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [fs]
    rw [hnsm]
    have hc : (nsq fun μ => (w μ x)ᴴ) = nsq fun μ => w μ x := by simp only [nsq, hs2_conjTranspose]
    rw [hc]
    have h2 : h x ^ 2 ≤ Hh ^ 2 := by
      have := hhb x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact mul_le_mul_of_nonneg_right h2 (nsq_nonneg _)
  -- the Cauchy–Schwarz step
  have hcs := cs3 S (fun κ ν x => χ x * √(nsq fun μ => Dv κ ν μ x)) (fun κ ν x => √(nsq fun μ => K κ ν μ x))
  have e1 : ∀ κ ν, ∑ μ : Fin 4, ∑ x, hs (Dv κ ν μ x) * hs (K κ ν μ x) ≤
      ∑ x, (χ x * √(nsq fun μ => Dv κ ν μ x)) * √(nsq fun μ => K κ ν μ x) := fun κ ν => by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ Blk S.toDomSeq (jj y') y'
    · simp only [χ, hx, ite_true, one_mul]; exact sum_hs_mul_le _ _
    · have hK0' : ∀ μ, K κ ν μ x = 0 := fun μ => hKs κ ν μ x hx
      simp only [hK0']
      have hz : hs (0 : Mat) = 0 := by simp [hs, hs2, ntr]
      simp only [hz, mul_zero, Finset.sum_const_zero]
      positivity
  have e2 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, (χ x * √(nsq fun μ => Dv κ ν μ x)) ^ 2 =
      ∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw a U κ (Dfw a U ν (Gc fs k)) x := by
    have step1 : ∀ κ ν, ∑ x, (χ x * √(nsq fun μ => Dv κ ν μ x)) ^ 2 = ∑ x, χ x ^ 2 * nsq (fun μ => Dv κ ν μ x) :=
      fun κ ν => Finset.sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (nsq_nonneg _)]
    simp only [step1]
    rw [Finset.sum_comm (f := fun κ ν => ∑ x, χ x ^ 2 * nsq (fun μ => Dv κ ν μ x))]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun x κ => ∑ ν : Fin 4, χ x ^ 2 * nsq fun k => Dbw a U κ (Dfw a U ν (Gc fs k)) x)]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_comm (f := fun κ x => χ x ^ 2 * nsq (fun μ => Dv κ a' μ x))]
  have e3 : ∑ κ : Fin 4, ∑ ν : Fin 4, ∑ x, (√(nsq fun μ => K κ ν μ x)) ^ 2 =
      ∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x := by
    simp only [Real.sq_sqrt (nsq_nonneg _)]
    rw [Finset.sum_congr rfl fun κ _ => Finset.sum_comm (f := fun ν x => nsq fun μ => K κ ν μ x)]
    rw [Finset.sum_comm (f := fun κ x => ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)]
  rw [e2, e3] at hcs
  have hb' : √(∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw a U κ (Dfw a U ν (Gc fs k)) x) ≤
      Kc * E7 * (Hh * √W2) := b.trans (mul_le_mul_of_nonneg_left hfsW (by positivity))
  have ha4 : 0 < SequenceAverages.a0 S ^ 4 := by positivity
  have hmain : SequenceAverages.a0 S ^ 4 * W2 ≤ SequenceAverages.a0 S ^ 4 * (Kc * E7 * Hh * Λ * √W2) := by
    rw [hW2]
    refine (Complex.re_le_norm _).trans ?_
    rw [hsym]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => norm_pairForm1_le S _ _).trans ?_
    simp only [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ ha4.le
    refine (Finset.sum_le_sum fun κ _ => Finset.sum_le_sum fun ν _ => e1 κ ν).trans (hcs.trans ?_)
    calc √(∑ x, χ x ^ 2 * ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun k => Dbw a U κ (Dfw a U ν (Gc fs k)) x) * Λ
        ≤ Kc * E7 * (Hh * √W2) * Λ := mul_le_mul_of_nonneg_right hb' hΛ
      _ = _ := by ring
  have hmain' : W2 ≤ Kc * E7 * Hh * Λ * √W2 := le_of_mul_le_mul_left hmain ha4
  have hsq := Real.sq_sqrt hW0
  have hs0 := Real.sqrt_nonneg W2
  have hR : 0 ≤ Kc * E7 * Hh * Λ := by positivity
  have : √W2 ≤ Kc * E7 * Hh * Λ := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon (lt_of_le_of_lt hR hcon)]
  calc √W2 ≤ Kc * E7 * Hh * Λ := this
    _ = Hh * (Kc * E7 * Λ) := by ring



set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the second group, `‖hG∇^*∇^*K‖₂`, for `G` on the torus**: with the hypotheses of
`Gs_bounds_dir`, for `K = (K_{κν})` supported in `Δ(y')` and `h` supported in `Δ(y)`,
`‖hGΣ_{κ,ν}D^*_κD^*_νK_{κν}‖₂ ≤ ‖h‖_∞K₂^{L²}e^{-(7/8)δ₁d(y, y')}‖K‖₂`, the differences at the spacing `a₀`. -/
theorem Gs_l2_dual_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM2' : 2 * (S.L : ℝ) ≤ RMS) (hRM18 : 18 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS)
        (hR1' : 1 ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        (hGG : G.carrier ≤ G.complexified)
        {X : Fin 4 → Site NF → Mat} {α₁ η δ0 δ₁ : ℝ}
        (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ0)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
        (hsmallTb : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
        (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (hKαc : Ko * (α₁ * S.L) ≤ c)
        (hKαc' : Ko' * (α₁ * S.L) ≤ c) (hε' : Real.exp (4 * (S.L : ℝ) ^ 3 * C' * (Ko' * (α₁ * S.L))) - 1 ≤ 1)
        (hα512 : α₁ ≤ 1 / 512) (hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1) (hαZ : 324 * CZ N * (S.L : ℝ) ^ 6 * α₁ ≤ 1)
        (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ0) ≤ RMS) (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ0) ≤ RMS)
        (hsmallT : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hsmallT0 : CTd S N δ0 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hRMθs : 32 * Real.log S.L / (thetaB S N δ0 / 2) ≤ RMS)
        (hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0) ≤ RMS)
        (hRMc : (S.toContSeq).r1 (1 / 2) (3 / 4 * δ0) ≤ RMS)
        (hRMa : (S.toContSeq).r1 (1 / 2) (1 / 8 * δ0) ≤ RMS)
        (hRMq : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0) ≤ RMS)
        (hRMq2 : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0 / 2) ≤ RMS)
        (hRMs8 : 32 * Real.log S.L / (thetaB S N δ0 / 4 / 2) ≤ RMS)
        (hRMc8 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4)) ≤ RMS)
        (hRMd2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4) / 2) ≤ RMS)
        (hRMds : 32 * Real.log S.L / (2 * (7 / 16 * (thetaB S N δ0 / 4))) ≤ RMS)
        (hRMp2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMps : 32 * Real.log S.L / (2 * (7 / 16 * thetaB S N δ0)) ≤ RMS)
        (hRMsum : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0) ≤ RMS)
        (hRMsum2 : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMss : 32 * Real.log S.L / (2 * (7 / 32 * thetaB S N δ0)) ≤ RMS)
        (hR1 : 1 ≤ S.R) (hRM2 : 2 * (S.L : ℝ) ≤ RMS) (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM)
        (hcutS : 8 * Real.exp (-(2 * (kap0 S N δ0 * (((S.L ^ S.mM : ℕ) : ℝ) / S.L)))) *
          Kbar S.L (kap0 S N δ0) (CIone S N δ0 (kap0 S N δ0)) Cbump ≤ 1 / 16)
        {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) (hΘ : ThetaIMS S N δ0 (Cloc S.L) ε ≤ 1 / 2)
        (hδ₁0 : 0 < δ₁) (hδ₁L : δ₁ ≤ 1 / (128 * S.L)) (hδ₁θ : δ₁ ≤ 1 / 4 * (7 / 32 * thetaB S N δ0))
        (hRMs₁ : 32 * Real.log S.L / δ₁ ≤ RMS) (hRM1₁ : (S.toContSeq).r1 (1 / 2) δ₁ ≤ RMS)
        (hRMF : Real.log S.L / RMS ≤ 7 / 64 * thetaB S N δ0)
        (hc : 0 < cDec S N δ0 α₁ η C Ko δ₁)
        (hc0 : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 (epsQ S N C Ko α₁ δ₁))
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq →
        ∀ {h : Site NF → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) → (∀ x, |h x| ≤ Hh) →
        ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site NF → Mat},
        (∀ κ ν μ x, x ∉ Blk S.toDomSeq (jj y') y' → K κ ν μ x = 0) →
        √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4,
            Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
              (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (K κ ν μ))) μ x) ≤
          Hh * (K2L S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  obtain ⟨c2, hc2, hWG⟩ := Wf_mem_Gc h₀ hh₀ G hGc
  refine ⟨min (min c1 c) c2, Ko, C, Ko', C', lt_min (lt_min hc1 hc') hc2, hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  have hαc1 : α₁ * S.L < c1 := lt_of_lt_of_le hαc ((min_le_left _ _).trans (min_le_left _ _))
  have hαc' : α₁ * S.L < c := lt_of_lt_of_le hαc ((min_le_left _ _).trans (min_le_right _ _))
  have hαc2 : α₁ * S.L < c2 := lt_of_lt_of_le hαc (min_le_right _ _)
  have hmc : min (min c1 c) c2 ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc hαc' (hKαc.trans hmc)
    (hKαc'.trans hmc) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc hαc1 ha
  have hWc := hWG S rfl hRM2' hn hGG H.hX H.hα0 hXc hαc2
  have hUc := cfgX_mem_Gc S hXc
  have hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z) := fun y hy x hx Z =>
    proj_Ad hG (hWc y hy x hx) Z
  have hK := H.hK (N := N)
  have hT := (H.block_inverse hRMb hRMs4 hsmallTb).1
  exact fun {_ _} hy hy' {_ _} hHh hhs hhb {_} hKs =>
    Gs_l2_dual_of_dir S V hU ha hGs hUc hW hK hT hy hy' hHh hhs hhb hKs

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the interchanged form `‖hG∇∇^*K‖₂` for `G` on the torus**: with the hypotheses of
`Gs_bounds_dir`, for `K = (K_{κν})` supported in `Δ(y')` and `h` supported in `Δ(y)`. -/
theorem Gs_l2_dual_fwbw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM2' : 2 * (S.L : ℝ) ≤ RMS) (hRM18 : 18 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS)
        (hR1' : 1 ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        (hGG : G.carrier ≤ G.complexified)
        {X : Fin 4 → Site NF → Mat} {α₁ η δ0 δ₁ : ℝ}
        (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ0)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
        (hsmallTb : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
        (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (hKαc : Ko * (α₁ * S.L) ≤ c)
        (hKαc' : Ko' * (α₁ * S.L) ≤ c) (hε' : Real.exp (4 * (S.L : ℝ) ^ 3 * C' * (Ko' * (α₁ * S.L))) - 1 ≤ 1)
        (hα512 : α₁ ≤ 1 / 512) (hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1) (hαZ : 324 * CZ N * (S.L : ℝ) ^ 6 * α₁ ≤ 1)
        (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ0) ≤ RMS) (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ0) ≤ RMS)
        (hsmallT : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hsmallT0 : CTd S N δ0 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hRMθs : 32 * Real.log S.L / (thetaB S N δ0 / 2) ≤ RMS)
        (hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0) ≤ RMS)
        (hRMc : (S.toContSeq).r1 (1 / 2) (3 / 4 * δ0) ≤ RMS)
        (hRMa : (S.toContSeq).r1 (1 / 2) (1 / 8 * δ0) ≤ RMS)
        (hRMq : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0) ≤ RMS)
        (hRMq2 : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0 / 2) ≤ RMS)
        (hRMs8 : 32 * Real.log S.L / (thetaB S N δ0 / 4 / 2) ≤ RMS)
        (hRMc8 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4)) ≤ RMS)
        (hRMd2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4) / 2) ≤ RMS)
        (hRMds : 32 * Real.log S.L / (2 * (7 / 16 * (thetaB S N δ0 / 4))) ≤ RMS)
        (hRMp2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMps : 32 * Real.log S.L / (2 * (7 / 16 * thetaB S N δ0)) ≤ RMS)
        (hRMsum : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0) ≤ RMS)
        (hRMsum2 : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMss : 32 * Real.log S.L / (2 * (7 / 32 * thetaB S N δ0)) ≤ RMS)
        (hR1 : 1 ≤ S.R) (hRM2 : 2 * (S.L : ℝ) ≤ RMS) (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM)
        (hcutS : 8 * Real.exp (-(2 * (kap0 S N δ0 * (((S.L ^ S.mM : ℕ) : ℝ) / S.L)))) *
          Kbar S.L (kap0 S N δ0) (CIone S N δ0 (kap0 S N δ0)) Cbump ≤ 1 / 16)
        {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) (hΘ : ThetaIMS S N δ0 (Cloc S.L) ε ≤ 1 / 2)
        (hδ₁0 : 0 < δ₁) (hδ₁L : δ₁ ≤ 1 / (128 * S.L)) (hδ₁θ : δ₁ ≤ 1 / 4 * (7 / 32 * thetaB S N δ0))
        (hRMs₁ : 32 * Real.log S.L / δ₁ ≤ RMS) (hRM1₁ : (S.toContSeq).r1 (1 / 2) δ₁ ≤ RMS)
        (hRMF : Real.log S.L / RMS ≤ 7 / 64 * thetaB S N δ0)
        (hc : 0 < cDec S N δ0 α₁ η C Ko δ₁)
        (hc0 : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 (epsQ S N C Ko α₁ δ₁))
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq →
        ∀ {h : Site NF → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) → (∀ x, |h x| ≤ Hh) →
        ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site NF → Mat},
        (∀ κ ν μ x, x ∉ Blk S.toDomSeq (jj y') y' → K κ ν μ x = 0) →
        √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4,
            Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
              (Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (K κ ν μ))) μ x) ≤
          Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  obtain ⟨c2, hc2, hWG⟩ := Wf_mem_Gc h₀ hh₀ G hGc
  refine ⟨min (min c1 c) c2, Ko, C, Ko', C', lt_min (lt_min hc1 hc') hc2, hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  have hαc1 : α₁ * S.L < c1 := lt_of_lt_of_le hαc ((min_le_left _ _).trans (min_le_left _ _))
  have hαc' : α₁ * S.L < c := lt_of_lt_of_le hαc ((min_le_left _ _).trans (min_le_right _ _))
  have hαc2 : α₁ * S.L < c2 := lt_of_lt_of_le hαc (min_le_right _ _)
  have hmc : min (min c1 c) c2 ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc hαc' (hKαc.trans hmc)
    (hKαc'.trans hmc) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc hαc1 ha
  have hWc := hWG S rfl hRM2' hn hGG H.hX H.hα0 hXc hαc2
  have hUc := cfgX_mem_Gc S hXc
  have hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z) := fun y hy x hx Z =>
    proj_Ad hG (hWc y hy x hx) Z
  have hK := H.hK (N := N)
  have hT := (H.block_inverse hRMb hRMs4 hsmallTb).1
  exact fun {_ _} hy hy' {_ _} hHh hhs hhb {_} hKs =>
    Gs_l2_dual_fwbw_of_dir S V hU ha hGs hUc hW hK hT hy hy' hHh hhs hhb hKs


set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the interchanged form `‖hG∇∇K‖₂` for `G` on the torus**: with the hypotheses of
`Gs_bounds_dir`, for `K = (K_{κν})` supported in `Δ(y')` and `h` supported in `Δ(y)`. -/
theorem Gs_l2_dual_fwfw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM2' : 2 * (S.L : ℝ) ≤ RMS) (hRM18 : 18 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS)
        (hR1' : 1 ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        (hGG : G.carrier ≤ G.complexified)
        {X : Fin 4 → Site NF → Mat} {α₁ η δ0 δ₁ : ℝ}
        (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ0)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
        (hsmallTb : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
        (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (hKαc : Ko * (α₁ * S.L) ≤ c)
        (hKαc' : Ko' * (α₁ * S.L) ≤ c) (hε' : Real.exp (4 * (S.L : ℝ) ^ 3 * C' * (Ko' * (α₁ * S.L))) - 1 ≤ 1)
        (hα512 : α₁ ≤ 1 / 512) (hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1) (hαZ : 324 * CZ N * (S.L : ℝ) ^ 6 * α₁ ≤ 1)
        (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ0) ≤ RMS) (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ0) ≤ RMS)
        (hsmallT : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hsmallT0 : CTd S N δ0 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hRMθs : 32 * Real.log S.L / (thetaB S N δ0 / 2) ≤ RMS)
        (hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0) ≤ RMS)
        (hRMc : (S.toContSeq).r1 (1 / 2) (3 / 4 * δ0) ≤ RMS)
        (hRMa : (S.toContSeq).r1 (1 / 2) (1 / 8 * δ0) ≤ RMS)
        (hRMq : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0) ≤ RMS)
        (hRMq2 : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0 / 2) ≤ RMS)
        (hRMs8 : 32 * Real.log S.L / (thetaB S N δ0 / 4 / 2) ≤ RMS)
        (hRMc8 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4)) ≤ RMS)
        (hRMd2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4) / 2) ≤ RMS)
        (hRMds : 32 * Real.log S.L / (2 * (7 / 16 * (thetaB S N δ0 / 4))) ≤ RMS)
        (hRMp2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMps : 32 * Real.log S.L / (2 * (7 / 16 * thetaB S N δ0)) ≤ RMS)
        (hRMsum : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0) ≤ RMS)
        (hRMsum2 : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMss : 32 * Real.log S.L / (2 * (7 / 32 * thetaB S N δ0)) ≤ RMS)
        (hR1 : 1 ≤ S.R) (hRM2 : 2 * (S.L : ℝ) ≤ RMS) (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM)
        (hcutS : 8 * Real.exp (-(2 * (kap0 S N δ0 * (((S.L ^ S.mM : ℕ) : ℝ) / S.L)))) *
          Kbar S.L (kap0 S N δ0) (CIone S N δ0 (kap0 S N δ0)) Cbump ≤ 1 / 16)
        {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) (hΘ : ThetaIMS S N δ0 (Cloc S.L) ε ≤ 1 / 2)
        (hδ₁0 : 0 < δ₁) (hδ₁L : δ₁ ≤ 1 / (128 * S.L)) (hδ₁θ : δ₁ ≤ 1 / 4 * (7 / 32 * thetaB S N δ0))
        (hRMs₁ : 32 * Real.log S.L / δ₁ ≤ RMS) (hRM1₁ : (S.toContSeq).r1 (1 / 2) δ₁ ≤ RMS)
        (hRMF : Real.log S.L / RMS ≤ 7 / 64 * thetaB S N δ0)
        (hc : 0 < cDec S N δ0 α₁ η C Ko δ₁)
        (hc0 : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 (epsQ S N C Ko α₁ δ₁))
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq →
        ∀ {h : Site NF → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) → (∀ x, |h x| ≤ Hh) →
        ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site NF → Mat},
        (∀ κ ν μ x, x ∉ Blk S.toDomSeq (jj y') y' → K κ ν μ x = 0) →
        √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4,
            Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
              (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (K κ ν μ))) μ x) ≤
          Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  obtain ⟨c2, hc2, hWG⟩ := Wf_mem_Gc h₀ hh₀ G hGc
  refine ⟨min (min c1 c) c2, Ko, C, Ko', C', lt_min (lt_min hc1 hc') hc2, hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  have hαc1 : α₁ * S.L < c1 := lt_of_lt_of_le hαc ((min_le_left _ _).trans (min_le_left _ _))
  have hαc' : α₁ * S.L < c := lt_of_lt_of_le hαc ((min_le_left _ _).trans (min_le_right _ _))
  have hαc2 : α₁ * S.L < c2 := lt_of_lt_of_le hαc (min_le_right _ _)
  have hmc : min (min c1 c) c2 ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc hαc' (hKαc.trans hmc)
    (hKαc'.trans hmc) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc hαc1 ha
  have hWc := hWG S rfl hRM2' hn hGG H.hX H.hα0 hXc hαc2
  have hUc := cfgX_mem_Gc S hXc
  have hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z) := fun y hy x hx Z =>
    proj_Ad hG (hWc y hy x hx) Z
  have hK := H.hK (N := N)
  have hT := (H.block_inverse hRMb hRMs4 hsmallTb).1
  exact fun {_ _} hy hy' {_ _} hHh hhs hhb {_} hKs =>
    Gs_l2_dual_fwfw_of_dir S V hU ha hGs hUc hW hK hT hy hy' hHh hhs hhb hKs

set_option maxHeartbeats 1600000 in
/-- **`thm:small-field`(vi), the interchanged form `‖hG∇^*∇K‖₂` for `G` on the torus**: with the hypotheses of
`Gs_bounds_dir`, for `K = (K_{κν})` supported in `Δ(y')` and `h` supported in `Δ(y)`. -/
theorem Gs_l2_dual_bwfw_dir (h₀ : ℕ) (hh₀ : 1 ≤ h₀) [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N) :
    ∃ c Ko C Ko' C' : ℝ, 0 < c ∧ 0 ≤ Ko ∧ 0 ≤ C ∧
      ∀ S : SeqDom, SequenceAverages.hS S = h₀ → ∀ (hRM2' : 2 * (S.L : ℝ) ≤ RMS) (hRM18 : 18 * (S.L : ℝ) ≤ RMS) (hRM11 : 11 * (S.L : ℝ) ≤ RMS)
        (hR1' : 1 ≤ S.R * S.L ^ S.mM)
        (hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
        (hGG : G.carrier ≤ G.complexified)
        {X : Fin 4 → Site NF → Mat} {α₁ η δ0 δ₁ : ℝ}
        (ΩD : Set (Site NF)) (H : ScalarHyp S X α₁ (Wf S (cfgX X)) η ΩD δ0)
        (hwide : ∀ x : Site NF, S.ef x ∈ S.Ω 1 → x ∈ ΩDm S ΩD)
        (hsmallTb : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4)
        (hXc : ∀ μ x, X μ x ∈ G.lieC) (hαc : α₁ * S.L < c) (hKαc : Ko * (α₁ * S.L) ≤ c)
        (hKαc' : Ko' * (α₁ * S.L) ≤ c) (hε' : Real.exp (4 * (S.L : ℝ) ^ 3 * C' * (Ko' * (α₁ * S.L))) - 1 ≤ 1)
        (hα512 : α₁ ≤ 1 / 512) (hω : 480 * (S.L : ℝ) ^ 4 * α₁ ≤ 1) (hαZ : 324 * CZ N * (S.L : ℝ) ^ 6 * α₁ ≤ 1)
        (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
        (hRMb : (S.toContSeq).r1 (1 / 2) (1 / 32 * δ0) ≤ RMS) (hRMs4 : 32 * Real.log S.L / (1 / 4 * δ0) ≤ RMS)
        (hsmallT : CTd S N δ0 α₁ η * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hsmallT0 : CTd S N δ0 0 0 * (S.toContSeq).c1 (1 / 2) (1 / 32 * δ0) ≤ gammaB N / 4)
        (hRMθs : 32 * Real.log S.L / (thetaB S N δ0 / 2) ≤ RMS)
        (hRMθc : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0) ≤ RMS)
        (hRMc : (S.toContSeq).r1 (1 / 2) (3 / 4 * δ0) ≤ RMS)
        (hRMa : (S.toContSeq).r1 (1 / 2) (1 / 8 * δ0) ≤ RMS)
        (hRMq : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0) ≤ RMS)
        (hRMq2 : (S.toContSeq).r1 (1 / 2) (thetaB S N δ0 / 2) ≤ RMS)
        (hRMs8 : 32 * Real.log S.L / (thetaB S N δ0 / 4 / 2) ≤ RMS)
        (hRMc8 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4)) ≤ RMS)
        (hRMd2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * (thetaB S N δ0 / 4) / 2) ≤ RMS)
        (hRMds : 32 * Real.log S.L / (2 * (7 / 16 * (thetaB S N δ0 / 4))) ≤ RMS)
        (hRMp2 : (S.toContSeq).r1 (1 / 2) (7 / 16 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMps : 32 * Real.log S.L / (2 * (7 / 16 * thetaB S N δ0)) ≤ RMS)
        (hRMsum : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0) ≤ RMS)
        (hRMsum2 : (S.toContSeq).r1 (1 / 2) (7 / 32 * thetaB S N δ0 / 2) ≤ RMS)
        (hRMss : 32 * Real.log S.L / (2 * (7 / 32 * thetaB S N δ0)) ≤ RMS)
        (hR1 : 1 ≤ S.R) (hRM2 : 2 * (S.L : ℝ) ≤ RMS) (hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM)
        (hcutS : 8 * Real.exp (-(2 * (kap0 S N δ0 * (((S.L ^ S.mM : ℕ) : ℝ) / S.L)))) *
          Kbar S.L (kap0 S N δ0) (CIone S N δ0 (kap0 S N δ0)) Cbump ≤ 1 / 16)
        {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1) (hΘ : ThetaIMS S N δ0 (Cloc S.L) ε ≤ 1 / 2)
        (hδ₁0 : 0 < δ₁) (hδ₁L : δ₁ ≤ 1 / (128 * S.L)) (hδ₁θ : δ₁ ≤ 1 / 4 * (7 / 32 * thetaB S N δ0))
        (hRMs₁ : 32 * Real.log S.L / δ₁ ≤ RMS) (hRM1₁ : (S.toContSeq).r1 (1 / 2) δ₁ ≤ RMS)
        (hRMF : Real.log S.L / RMS ≤ 7 / 64 * thetaB S N δ0)
        (hc : 0 < cDec S N δ0 α₁ η C Ko δ₁)
        (hc0 : 0 < (2 ^ 13 * Cloc S.L)⁻¹ - Econj S N δ0 α₁ η 0 (epsQ S N C Ko α₁ δ₁))
        (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0),
      ∀ {y y' : Site NF}, y ∈ detB S.toDomSeq → y' ∈ detB S.toDomSeq →
        ∀ {h : Site NF → ℝ} {Hh : ℝ}, 0 ≤ Hh → (∀ x, x ∉ Blk S.toDomSeq (jj y) y → h x = 0) → (∀ x, |h x| ≤ Hh) →
        ∀ {K : Fin 4 → Fin 4 → Fin 4 → Site NF → Mat},
        (∀ κ ν μ x, x ∉ Blk S.toDomSeq (jj y') y' → K κ ν μ x = 0) →
        √(∑ x, h x ^ 2 * nsq fun μ => GsD S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1 ΩD ha (fun μ => ∑ κ : Fin 4, ∑ ν : Fin 4,
            Dbw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) κ
              (Dfw (((SequenceAverages.a0 S : ℝ) : ℂ)) (cfgX X) ν (K κ ν μ))) μ x) ≤
          Hh * (K2Lb S δ₁ (CsV S N δ0 α₁ (cDec S N δ0 α₁ η C Ko δ₁)) (864 * Real.sqrt 8 * N * (S.L : ℝ) ^ 8) * Real.exp (-(7 / 8 * δ₁ * S.dF y y')) *
            √(∑ x, ∑ κ : Fin 4, ∑ ν : Fin 4, nsq fun μ => K κ ν μ x)) := by
  obtain ⟨c1, hc1, hB⟩ := ops_bridge_dir h₀ hh₀ G hGc hG
  obtain ⟨c, Ko, C, Ko', C', hc', hKo, hC, hV⟩ := vecHyp_dir h₀ hh₀ G hGc hG hN
  obtain ⟨c2, hc2, hWG⟩ := Wf_mem_Gc h₀ hh₀ G hGc
  refine ⟨min (min c1 c) c2, Ko, C, Ko', C', lt_min (lt_min hc1 hc') hc2, hKo, hC, ?_⟩
  intro S hSL
  subst hSL
  intro hRM2' hRM18 hRM11 hR1' hn hGG X α₁ η δ0 δ₁ ΩD H hwide hsmallTb hXc hαc hKαc hKαc' hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS ε hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0 ha
  have hαc1 : α₁ * S.L < c1 := lt_of_lt_of_le hαc ((min_le_left _ _).trans (min_le_left _ _))
  have hαc' : α₁ * S.L < c := lt_of_lt_of_le hαc ((min_le_left _ _).trans (min_le_right _ _))
  have hαc2 : α₁ * S.L < c2 := lt_of_lt_of_le hαc (min_le_right _ _)
  have hmc : min (min c1 c) c2 ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨V, hU⟩ := hV S rfl hRM2' hRM18 hRM11 hR1' hn hGG ΩD H hwide hsmallTb hXc hαc' (hKαc.trans hmc)
    (hKαc'.trans hmc) hε' hα512 hω hαZ hM hR hRMb hRMs4 hsmallT hsmallT0 hRMθs hRMθc hRMc hRMa hRMq hRMq2 hRMs8 hRMc8 hRMd2 hRMds hRMp2 hRMps hRMsum hRMsum2 hRMss hR1 hRM2 hRMn hcutS hε0 hε hΘ hδ₁0 hδ₁L hδ₁θ hRMs₁ hRM1₁ hRMF hc hc0
  obtain ⟨-, -, -, hGs⟩ := hB S rfl hRM2' hn hGG ΩD H hwide hRMb hRMs4 hsmallTb hXc hαc1 ha
  have hWc := hWG S rfl hRM2' hn hGG H.hX H.hα0 hXc hαc2
  have hUc := cfgX_mem_Gc S hXc
  have hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z) := fun y hy x hx Z =>
    proj_Ad hG (hWc y hy x hx) Z
  have hK := H.hK (N := N)
  have hT := (H.block_inverse hRMb hRMs4 hsmallTb).1
  exact fun {_ _} hy hy' {_ _} hHh hhs hhb {_} hKs =>
    Gs_l2_dual_bwfw_of_dir S V hU ha hGs hUc hW hK hT hy hy' hHh hhs hhb hKs


end SFBounds
end CoreLean

end
