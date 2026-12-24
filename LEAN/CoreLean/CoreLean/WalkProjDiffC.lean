/-
The difference of the block inverses of the given and of a local sequence (BALABAN_CORE.tex,
`lem:projection-difference`(ii)): for the data `ν` supported in `□` and `y ∈ 𝐁 ∩ □`,
`((C - C_□)ν)(y) = -(C(ρ₁ + ρ₂ + ρ₃))(y)` (`CB_sub_Cq`), and "composing with `C`, with the rate `δ/32` and `S = 0`, the
values of `Cρ₁` and `Cρ₂` at `y` are bounded …; `Cρ₃ = C(1 - χ₁)Xχ₁C_□ν` is a product in which, in the proof of
`lem:composition`, the point after `C` lies outside `□̃¹` and so at the distance of at least `M/L³` from `y ∈ □`": on the
fine model, `lem:composition` of the block bound of `C` with `rho1_BB` and `rho2_BB`, and `BB_comp_far` with
`rho3_BB`, the distance being `dF_far_in`. The parts carry the gains `e^{-(δ/2)M/L³}` (`ρ₁`), the constant `K₂` of
`domain_diff_iii_sq` (`ρ₂`, which contains its own gain), and `e^{-(δ/16)M/L³}` (`ρ₃`).

* `CB_neg`; `C_diff_parts`.
-/
module

public import CoreLean.WalkProjDiffRho
public import CoreLean.WalkBlockInvParts

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

lemma CB_neg {S : SeqDom} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (μ : Site (SequenceAverages.N0 S) → Mat) : CB hG U (-μ) = -CB hG U μ := by
  unfold CB; rw [map_neg, map_neg, map_neg]

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

open scoped Classical in
include hq in
/-- **`lem:projection-difference`(ii) from the bounds of the parts**: for the data `ν` (`Eν = ν`) supported in `□` and
`y ∈ 𝐁 ∩ □`, `|((C - C_□)ν)(y)| ≤ (B₁ + B₂ + B₃)a_y^{-4}Σ_{y' ∈ □}e^{-(δ/8)d(y, y')}|ν(y')|`, with
`B₁ = c(b_C·c_□L⁴b_{X_□}√NK_ce^{-(δ/2)M/L³})`, `B₂ = c(b_C·cL⁴b_M√NK_c)` (`b_M` the constant of `mid_on_chi`), and
`B₃ = c(b_C·cL⁴b_X√NK_c)e^{-(δ/16)M/L³}`, given the block bound `(b_C, -4, δ_C)` of `C = EA'^{-1}E`. -/
theorem C_diff_parts [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    (hA : IsUnit (Acorner (S := S) hG U))
    (hKl : IsUnit (ckern (piB (cubeT hM hR hq hme heM) hG (cubeD (S := S) hM hR hq hme heM))
      (Mop (Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq hme heM))
        (Qpseq (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U)
        (QpseqStar (cubeT hM hR hq hme heM) (fun _ => True) (fun W => LogM (W : Mat)) U))))
    (hπG : ∀ v, piF0 hG Set.univ (Ring.inverse (DeltaC S U) v) = Ring.inverse (DeltaC S U) (piF0 hG Set.univ v))
    (hπGT : ∀ v, piF0 hG Set.univ (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        (cubeD (S := S) hM hR hq hme heM) v) =
      Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
        (piF0 hG Set.univ v))
    (hGpS : ∀ v, Gp S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Set.univ v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Ring.inverse (DeltaC S U) v))
    (hGpT : ∀ v, Gp (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq hme heM) v =
      ((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2 • piF0 hG Set.univ (Gp' (cubeT hM hR hq hme heM).toDomSeq U
        (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) v))
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    {K2 κ Kc θ bX ρX bXq ρq bC δC δ cS cT : ℝ} (hK2 : 0 ≤ K2) (hKc : 0 ≤ Kc) (hbX : 0 ≤ bX) (hbXq : 0 ≤ bXq)
    (hbC : 0 ≤ bC) (hδ : 0 ≤ δ) (hδθ : δ ≤ θ) (hδκ : δ ≤ κ) (hδX : δ ≤ ρX) (hδq : δ / 2 ≤ ρq) (hδC : δ ≤ δC)
    (hsq : ∀ (g : Site (SequenceAverages.N0 S) → Mat) (y' : Bp S), chiC hM hR (q := q) y'.1 ≠ 0 → ∀ {gs : ℝ},
      0 ≤ gs → (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ (y : Bp S) {x : Site (SequenceAverages.N0 S)}, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 →
        ‖DqL hM hR hq hme heM U g x‖ ≤ K2 * (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) * Real.exp (-(κ * dB S y y')) * gs)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (hX : BB (aB S) (dB S) (XgD S hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bX (2 + 2) ρX)
    (hXq : BB (aB (cubeT hM hR hq hme heM)) (dB (cubeT hM hR hq hme heM)) (XqD hM hR hq hme heM hG U)
      (nrmD (cubeT hM hR hq hme heM)) (nrmD (cubeT hM hR hq hme heM)) Finset.univ Finset.univ bXq (2 + 2) ρq)
    (hC : BB (aB S) (dB S) (CB hG U) (nrmD S) (nrmD S) Finset.univ Finset.univ bC (-4) δC)
    (hεS : 4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ δ / 8)
    (hεT : 4 * (Real.log (cubeT hM hR hq hme heM).L / (((cubeT hM hR hq hme heM).R *
      (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ)) ≤ δ / 8)
    (hsumS : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 16 * dB S y z)) ≤ cS)
    (hsumT : ∀ y : Bp (cubeT hM hR hq hme heM), ∑ z : Bp (cubeT hM hR hq hme heM),
      Real.exp (-(δ / 8 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT)
    (ν : Site (SequenceAverages.N0 S) → Mat) (hνE : EB hG ν = ν) (hνi : hmul (inC hM hR (q := q)) ν = ν)
    (y : Bp S) (hy : y ∈ inF hM hR (q := q)) :
    ‖CB hG U ν y.1 - CqD hM hR hq hme heM hG U ν y.1‖ ≤
      (cS * (bC * (cT * (S.L : ℝ) ^ 4 * (bXq * (Real.sqrt N * Kc *
          Real.exp (-(δ / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))))))) +
        cS * (bC * (cS * (S.L : ℝ) ^ 4 * ((Real.sqrt N * 2 * ((SequenceAverages.a0 S) ^ 2 *
          (SequenceAverages.a0 S) ^ 2 * Real.sqrt N) * (K2 * 2)) * (Real.sqrt N * Kc)))) +
        cS * (bC * (cS * (S.L : ℝ) ^ 4 * (bX * (Real.sqrt N * Kc)))) *
          Real.exp (-(δ / 16 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3)))) *
        aB S y ^ (-4 : ℤ) * ∑ y' ∈ inF hM hR (q := q), Real.exp (-(δ / 8 * dB S y y')) * nrmD S ν y' := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε0 : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg hL1) (by positivity)
  have hnD : ∀ (v : Site (SequenceAverages.N0 S) → Mat) y, 0 ≤ nrmD S v y := fun v y => nrmD_nonneg _ v y
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have ha0 := SequenceAverages.a0_pos S
  have hs := sM_pos (S := S) q.1
  have hcS : 0 ≤ cS := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumS ⟨y0, hy0⟩)
  have hcT : 0 ≤ cT := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB (cubeT hM hR hq hme heM) 0⟩⟩ :
      Nonempty (Bp (cubeT hM hR hq hme heM)))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumT ⟨y0, hy0⟩)
  have hd : ∀ y z : Bp S, 0 ≤ dB S y z := fun y z => dB_nonneg _ y z
  have hsum4 : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ / 4 * dB S y z)) ≤ cS := fun y =>
    (sum_exp_rate_le (fun z => dB S y z) (fun z => hd y z) (by linarith)).trans (hsumS y)
  have hsum8 : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * (δ / 2) / 2 * dB S y z)) ≤ cS := fun y =>
    (sum_exp_rate_le (fun z => dB S y z) (fun z => hd y z) (by linarith)).trans (hsumS y)
  have hε00 : ((0 : ℤ).natAbs : ℝ) * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * (δ / 4) / 2 := by
    simp only [Int.natAbs_zero, Nat.cast_zero, zero_mul]; positivity
  have hε00' : ((0 : ℤ).natAbs : ℝ) * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * (δ / 2) / 2 := by
    simp only [Int.natAbs_zero, Nat.cast_zero, zero_mul]; positivity
  have hpow0 : ((0 : ℤ).natAbs) = 0 := rfl
  -- the parts
  have h1 := rho1_BB hM hR hq hme heM hG U hKc hbXq hδ hδθ hδq hloc hXq hεT hsumT
  have h2 := rho2_BB hM hR hq hme heM hG U hπG hπGT hGpS hGpT hWS hK2 hKc hδ hδθ hδκ hsq hloc hεS hsum4
  have h3 := rho3_BB hM hR hq hme heM hG U hbX hKc hδ hδθ hδX hX hloc hεS hsum4
  -- `C` composed with the parts
  have hC4 := BB_rate_mono hd hnD (fun y _ => by have := aB_pos S y; positivity)
    (by linarith : δ / 4 ≤ δC) hC
  have hC2 := BB_rate_mono hd hnD (fun y _ => by have := aB_pos S y; positivity)
    (by linarith : δ / 2 ≤ δC) hC
  have k1 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnD hnD
    hbC (by positivity) (by positivity : (0 : ℝ) ≤ δ / 4) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hε00
    (fun y => by rw [show (1 : ℝ) / 2 * (δ / 4) / 2 = δ / 16 by ring]; exact hsumS y) hC4 h1
  have k2 := BB_comp (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnD hnD
    hbC (by positivity) (by positivity : (0 : ℝ) ≤ δ / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hε00' hsum8 hC2 h2
  have hCin := BB_hmul_out S (φ := inC hM hR (q := q)) (inC_abs hM hR) hC2
  have hfar : ∀ y ∈ Finset.univ.filter (fun y : Bp S => inC hM hR (q := q) y.1 ≠ 0),
      ∀ z ∈ Finset.univ.filter (fun y : Bp S => 1 - chiC hM hR (q := q) y.1 ≠ 0),
        (S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 ≤ dB S y z := fun y hy z hz => by
    unfold dB
    rw [S.dF_comm]
    exact dF_far_in hM hR hq (one_sub_chiC_ne hM hR (Finset.mem_filter.1 hz).2) (inC_ne hM hR (Finset.mem_filter.1 hy).2)
  have k3 := BB_comp_far (aB_pos S) hd (fun x y z => S.dF_triangle x.1 y.1 z.1) hL1 hε0 (aB_up S) (aB_dn S) hnD hnD
    hbC (by positivity) (by positivity : (0 : ℝ) ≤ δ / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hε00'
    (fun y => by rw [show (1 : ℝ) / 2 * (δ / 2) / 4 = δ / 16 by ring]; exact hsumS y) hfar hCin h3
  rw [hpow0, pow_zero, mul_one] at k1 k2 k3
  -- the three bounds at `y`, at the rate `δ/8`
  have hyi : inC hM hR (q := q) y.1 ≠ 0 := (Finset.mem_filter.1 hy).2
  have hy1 := inC_ne hM hR hyi
  have hinC1 : inC hM hR (q := q) y.1 = 1 := if_pos hy1
  have hmono : ∀ r : ℝ, δ / 8 ≤ r → ∑ y' ∈ inF hM hR (q := q), Real.exp (-(r * dB S y y')) * nrmD S ν y' ≤
      ∑ y' ∈ inF hM hR (q := q), Real.exp (-(δ / 8 * dB S y y')) * nrmD S ν y' := fun r hr =>
    Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith [hd y y'])) (hnD _ _)
  have ha4 : 0 < aB S y ^ (-4 : ℤ) := zpow_pos (aB_pos S y) _
  set sum8 := ∑ y' ∈ inF hM hR (q := q), Real.exp (-(δ / 8 * dB S y y')) * nrmD S ν y' with hsum8
  have e1 := (k1 ν y).2 (Finset.mem_univ _)
  have e2 := (k2 ν y).2 (Finset.mem_univ _)
  have e3 := (k3 ν y).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyi⟩)
  simp only [Function.comp_apply, hνi] at e1 e2 e3
  rw [show (-4 : ℤ) + 0 = -4 by norm_num] at e1 e2 e3
  -- the identity
  have hχν : chiq hM hR q ν = ν := by
    funext z
    show ((chiC hM hR (q := q) z : ℝ) : ℂ) • ν z = ν z
    by_cases h0 : inC hM hR (q := q) z = 0
    · have hz : ν z = 0 := by
        rw [← hνi]
        show ((inC hM hR (q := q) z : ℝ) : ℂ) • ν z = 0
        rw [h0]; simp
      rw [hz, smul_zero]
    · have := inC_ne hM hR h0
      rw [show chiC hM hR (q := q) z = 1 from if_pos (by linarith)]; simp
  have hid := CB_sub_Cq hM hR hq hme heM hG U hA hKl hνE hχν (y := y.1) (by linarith)
  rw [hid, norm_neg]
  have n1 : ‖CB hG U (rho1 hM hR hq hme heM hG U ν) y.1‖ =
      nrmD S (CB hG U (hmul (chiC hM hR (q := q)) (XqD hM hR hq hme heM hG U
        (hmul (fun z => 1 - chiC hM hR (q := q) z) (CqD hM hR hq hme heM hG U ν))))) y := by
    rw [show rho1 hM hR hq hme heM hG U ν = -(hmul (chiC hM hR (q := q)) (XqD hM hR hq hme heM hG U
        (hmul (fun z => 1 - chiC hM hR (q := q) z) (CqD hM hR hq hme heM hG U ν)))) from rfl, CB_neg,
      Pi.neg_apply, norm_neg]
    rfl
  have n3 : ‖CB hG U (rho3 hM hR hq hme heM hG U ν) y.1‖ =
      nrmD S (hmul (inC hM hR (q := q)) (CB hG U (rho3 hM hR hq hme heM hG U ν))) y := by
    rw [nrmD_hmul, hinC1, abs_one, one_mul]; rfl
  have m1 : ‖CB hG U (rho1 hM hR hq hme heM hG U ν) y.1‖ ≤
      cS * (bC * (cT * (S.L : ℝ) ^ 4 * (bXq * (Real.sqrt N * Kc *
        Real.exp (-(δ / 2 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))))))) * aB S y ^ (-4 : ℤ) * sum8 := by
    rw [n1]
    refine e1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact hmono _ (by linarith)
  have m2 : ‖CB hG U (rho2 hM hR hq hme heM hG U ν) y.1‖ ≤
      cS * (bC * (cS * (S.L : ℝ) ^ 4 * ((Real.sqrt N * 2 * ((SequenceAverages.a0 S) ^ 2 *
        (SequenceAverages.a0 S) ^ 2 * Real.sqrt N) * (K2 * 2)) * (Real.sqrt N * Kc)))) * aB S y ^ (-4 : ℤ) * sum8 := by
    refine (le_of_eq_of_le rfl e2).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact hmono _ (by linarith)
  have m3 : ‖CB hG U (rho3 hM hR hq hme heM hG U ν) y.1‖ ≤
      cS * (bC * (cS * (S.L : ℝ) ^ 4 * (bX * (Real.sqrt N * Kc)))) *
        Real.exp (-(δ / 16 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))) * aB S y ^ (-4 : ℤ) * sum8 := by
    rw [n3]
    refine e3.trans ?_
    rw [show (1 : ℝ) / 2 * (δ / 2) / 4 = δ / 16 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact hmono _ (by linarith)
  calc ‖(CB hG U (rho1 hM hR hq hme heM hG U ν) + CB hG U (rho2 hM hR hq hme heM hG U ν) +
        CB hG U (rho3 hM hR hq hme heM hG U ν)) y.1‖
      ≤ ‖CB hG U (rho1 hM hR hq hme heM hG U ν) y.1‖ + ‖CB hG U (rho2 hM hR hq hme heM hG U ν) y.1‖ +
          ‖CB hG U (rho3 hM hR hq hme heM hG U ν) y.1‖ := by
        rw [Pi.add_apply, Pi.add_apply]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
        refine (add_le_add (add_le_add m1 m2) m3).trans (le_of_eq ?_)
        ring

end WalkLocal
end CoreLean

end
