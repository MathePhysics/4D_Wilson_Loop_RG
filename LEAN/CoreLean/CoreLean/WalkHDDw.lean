/-
`thm:walks`(iv) of BALABAN_CORE.tex for the walk terms with differences on both sides, the Hölder norm of
`ζ𝒟G'_ω𝒟'λ` in the local form, for `λ` supported in `Δ̃(y')`, `‖λ‖_∞ ≤ F`, with the Hölder norm `H_λ` at the scale
`j(y')` formed with the transports of `𝐔`.

For `|ω| ≥ 1` the first factor is bounded by `HDFfac_bound` (the Hölder norm of `ζ𝒟F_{□₀}w`), the middle ones as in
`walks_Gp_D`, the last one at the single blocks by `EDF_fac`, and `walk_bound_phi_last1` sums the walk; for `|ω| = 0`
the term is `ζ𝒟F_{□₀}𝒟'λ`, bounded by `HDFD_fac`.

* `walks_Gp_H_DD`, `walks_Gp_H_DD0`.
-/
module

public import CoreLean.WalkDDw
public import CoreLean.WalksGL2
public import CoreLean.WalkSecH3
public import CoreLean.WalkHolderT

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices Blocks SmallFieldBlocks SmallFieldDecay SFBounds SFLocal SequenceOperators SFBox WalkBridge PartitionUnity WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option maxHeartbeats 25600000 in
/-- **`thm:walks`(iv) for `𝒟G'_ω𝒟'`, `|ω| ≥ 1`, the Hölder norm of `ζ𝒟G'_ω𝒟'λ` in the local form.** -/
theorem walks_Gp_H_DD [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM), S.L = L → 3 ≤ S.mM → 2 ≤ e → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          (∀ (q : (WalkBridge.toScales S hM hR).Idx), (WalkBridge.toDomains S hM hR).InD q →
            SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁) →
          (S.toContSeq).r1 (3 / 8) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ {C1 C2 : ℝ}, 0 ≤ C1 → (∀ x y, |prof x - prof y| ≤ C1 * |x - y|) → 0 ≤ C2 →
            (∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|)) →
            ∀ (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) (q₀ qn : (WalkBridge.toScales S hM hR).Idx)
              (l : List (WalkBridge.toScales S hM hR).Idx) (lam : Site (SequenceAverages.N0 S) → Mat) (y y' : Bp S),
              y ∈ ptsB hM hR q₀ → ∀ {F Hl β : ℝ}, 0 ≤ F → 0 ≤ Hl → 0 < β → β ≤ 1 / 2 →
              (∀ x', (S.L : ℝ) ^ (S.toDomSeq).sc y'.1 ≤ (Blocks.dinf x' y'.1 : ℝ) → lam x' = 0) →
              (∀ x', ‖lam x'‖ ≤ F) →
              Transports.holderNorm S.L ((S.toDomSeq).sc y'.1) U β (fun (_ : Unit) => lam) ≤ Hl →
              ∀ (Dω : ℝ), IsLow (ptsB hM hR) (fun y z => S.dF y.1 z.1) (l ++ [qn]) y y' Dω →
              ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
              (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y.1 ≤ (dinf x y.1 : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
              (∀ x x', (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 →
                |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y.1) ^ β) →
              Transports.holderNorm S.L ((S.toDomSeq).sc y.1) U β
                  (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
                    Dd b U κ (walkTerm (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀
                      (l ++ [qn]) (Dd b' U ν lam)) x) ≤
                bHDF S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 C2 Zβ Zi ((S.toDomSeq).sc y.1) *
                    (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM *
                      (S.toContSeq).c1 (3 / 8) (dsf0 S)) ^ l.length *
                  ((S.toContSeq).c1 (3 / 8) (dsf0 S) *
                    (KEu S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 C2 * S.L *
                      ((S.L : ℝ) ^ (S.toDomSeq).sc y.1)⁻¹) * (F + Hl)) *
                  Real.exp (-((7 / 8 * dsf0 S - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * Dω)) := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall hRM' C1 C2 hC10 hC1 hC20 hC2
    b κ b' ν q₀ qn l lam y y' hy F Hl β hF hHl0 hβ0 hβ1 hsupp hbd hHl Dω hD ζ Zβ Zi hZβ hZi hζs hζb hζm
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL hm hRe U α α₁ hα hα₁ hsum hsa (hsmall q hq)
  have hδ0 := dsf0_pos S
  have hRM : (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := (r1_716_le S hδ0).trans hRM'
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hCs : (0 : ℝ) ≤ Csc S N := by unfold Csc; positivity
  have hKH := SFLocal.KH_ge (1 / 2 : ℝ) (by norm_num)
  have hKD := SFLocal.KD_ge (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hCv : 0 ≤ Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
    unfold Cv SFBounds.C2 CTh CF SFLocal.Ksf Csc Summation.ContSeq.c1; positivity
  have hCg : 0 ≤ Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) := by
    unfold Cg Cd SFBounds.C2 CTh CF SFLocal.Ksf SFLocal.Ksfb Csc Summation.ContSeq.c1; positivity
  have hb : 0 ≤ Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM := by
    unfold Cw; positivity
  have hsN := Real.sqrt_nonneg N
  have hbF1 : ∀ y : Bp S, 0 ≤ Real.sqrt N * Cuw1 S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1
      ((S.toDomSeq).sc y.1) := fun y => mul_nonneg hsN (by unfold Cuw1; positivity)
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hβ1' : β < 1 := by linarith
  have hα' : 0 ≤ 18 * (S.L : ℝ) ^ 2 * (α + α₁) := by positivity
  -- the constants
  have hKEu : 0 ≤ KEu S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 C2 := by
    have hC0 : 0 ≤ SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β :=
      C2nd_nonneg S hδ0.le hCs (by positivity) hα' hβ0 hβ1' 1
    have hNW : 0 ≤ NW S := by unfold NW; positivity
    have hK11 : 0 ≤ KDV1 S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β 1 1 := by unfold KDV1 Lw; positivity
    have hNS := NSf_nonneg S (dsf0 S)
    unfold KEu Km1 Km2; positivity
  set ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) with hεdef
  have hRMS := S.RMS_pos
  have hε0 : 0 ≤ ε := div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) hRMS.le
  have hε8 : ε ≤ dsf0 S / 8 := logL_div_le S hδ0 hRM
  have hδε : 0 < 7 / 8 * dsf0 S - ε := by linarith
  have hsm : ∀ x : Bp S, ∑ z : Bp S, Real.exp (-((7 / 8 * dsf0 S - ε) / 2 * S.dF x.1 z.1)) ≤
      (S.toContSeq).c1 (3 / 8) (dsf0 S) :=
    fun x => (Finset.sum_le_sum fun z _ => Real.exp_le_exp.2 (by
      have h0 : (0 : ℝ) ≤ S.dF x.1 z.1 := ENNReal.toReal_nonneg
      nlinarith)).trans (hsum_inst38 S hRM' x)
  -- the factors
  have hE : ∀ q, FBound (nrmB S) (fun y z => S.dF y.1 z.1) (7 / 8 * dsf0 S)
      (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q) (ptsB hM hR q)
      (fun _ => Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) C1 C2 / (S.L : ℝ) ^ S.mM) := fun q μ y => by
    by_cases hq : (WalkBridge.toDomains S hM hR).InD q
    · obtain ⟨B, u, huG, -, -, -, hGp, H, hDl, hDg, -⟩ := data q hq
      have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        fun x => G.unitary _ (huG x)
      exact ⟨fun hy => Efac_vanish hM hR hme heM U q μ hy,
        fun hy => Efac_bound hM hR hme heM hM3 U hq B u hu H hGp hDl hDg hC10 hC1 hC20 hC2 μ hy⟩
    · exact ⟨fun hy => Efac_vanish hM hR hme heM U q μ hy,
        fun hy => absurd (InD_of_ptsQ hM hR ((mem_ptsB hM hR).1 hy)) hq⟩
  -- the last factor at the single blocks
  set μ := Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) qn (Dd b' U ν lam) with hμdef
  have hμ0 : ∀ z, z ∉ ptsB hM hR qn → nrmB S μ z = 0 := fun z hz => Efac_vanish hM hR hme heM U qn _ hz
  have hμ : ∀ z ∈ ptsB hM hR qn, nrmB S μ z ≤
      (KEu S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 C2 * S.L * ((S.L : ℝ) ^ (S.toDomSeq).sc y.1)⁻¹) *
        Real.exp (ε * S.dF y.1 z.1) * Real.exp (-(7 / 8 * dsf0 S * S.dF y'.1 z.1)) * (F + Hl) := by
    intro z hz
    have hzQ := (mem_ptsB hM hR).1 hz
    have hq := InD_of_ptsQ hM hR hzQ
    have hR0 : 0 ≤ (KEu S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 C2 * S.L *
        ((S.L : ℝ) ^ (S.toDomSeq).sc y.1)⁻¹) * Real.exp (ε * S.dF y.1 z.1) *
          Real.exp (-(7 / 8 * dsf0 S * S.dF y'.1 z.1)) * (F + Hl) := by positivity
    by_cases hy'Q : y'.1 ∈ ptsQt hM hR (q := qn)
    · obtain ⟨B, u, huG, -, -, -, hGp, H, hDl, hDg, hbond⟩ := data qn hq
      have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        fun x => G.unitary _ (huG x)
      refine nrmB_le_of hR0 fun x hx => ?_
      have hbx : bc S.toDomSeq x = z.1 := bc_of_mem_blk S.toDomSeq z.2 hx
      rw [hμdef, Efac_apply, GC_apply hM hR hme heM U hq]
      have hE1 := EDF_fac hM hR hq hme heM hM3 U B u hu H hGp hDl hDg hbond hC10 hC1 hC20 hC2 hzQ hbx hy'Q hF hHl0
        hβ0 hβ1 hsupp hbd hHl b' ν
      have hdsf : dsf0 (cubeT hM hR hq hme heM) = dsf0 S := rfl
      rw [hdsf] at hE1
      refine hE1.trans ?_
      have hp := (pow_sc_le_dF S y.1 z.1).2
      have hcomm : S.dF z.1 y'.1 = S.dF y'.1 z.1 := S.dF_comm z.1 y'.1
      rw [hcomm]
      have hKE : KEu (cubeT hM hR hq hme heM) S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 C2 =
          KEu S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 C2 := rfl
      rw [hKE]
      have hK : 0 ≤ KEu S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 C2 * (F + Hl) :=
        mul_nonneg hKEu (by positivity)
      calc KEu S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 C2 * (F + Hl) *
            ((S.L : ℝ) ^ (S.toDomSeq).sc z.1)⁻¹ * Real.exp (-(7 / 8 * dsf0 S * S.dF y'.1 z.1))
          ≤ KEu S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 C2 * (F + Hl) *
            (S.L * ((S.L : ℝ) ^ (S.toDomSeq).sc y.1)⁻¹ * Real.exp (ε * S.dF y.1 z.1)) *
              Real.exp (-(7 / 8 * dsf0 S * S.dF y'.1 z.1)) := by gcongr
        _ = _ := by ring
    · have h0 : μ = 0 := Efac_of_hmul_zero hM hR hme heM U qn
        (hmulD_zero_of_not_ptsQt hM hR U y'.2 hy'Q hsupp b' ν)
      rw [h0]
      refine nrmB_le_of hR0 fun x _ => ?_
      simp only [Pi.zero_apply, norm_zero]
      exact hR0
  -- the first factor
  have hq₀ : (WalkBridge.toDomains S hM hR).InD q₀ := InD_of_ptsQ hM hR ((mem_ptsB hM hR).1 hy)
  obtain ⟨B₀, u₀, huG₀, -, -, -, hGp₀, H₀, -, -, hbond₀⟩ := data q₀ hq₀
  have hu₀ : ∀ x, ((u₀ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG₀ x)
  have hbF : 0 ≤ bHDF S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 C2 Zβ Zi ((S.toDomSeq).sc y.1) := by
    have hα0 : (0 : ℝ) ≤ α + α₁ := by linarith
    have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 2) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
    have hCd : 0 ≤ Cd S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
      unfold Cd Ksfb CTh CF; positivity
    have hC2' : 0 ≤ SFBounds.C2 S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
      unfold SFBounds.C2 Ksf CTh CF; positivity
    have hKs : 0 ≤ Ksfb (4 * N * (S.L : ℝ) ^ 4) β := by
      unfold Ksfb; have := KH_ge β hβ1'; have := KD_ge β hβ0 hβ1'; positivity
    have hCTh : 0 ≤ CTh S (dsf0 S) (Csc S N) := by unfold CTh CF; positivity
    have hKhb : 0 ≤ Khb S N (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β := by
      unfold Khb; positivity
    unfold bHDF QDFu
    positivity
  -- the walk
  rw [walkTerm_apply, applyE_snoc]
  exact walk_bound_phi_last1 (nrm := nrmB S) (pts := ptsB hM hR) (d := fun y z => S.dF y.1 z.1)
    (fun v y => nrmB_nonneg v y) (fun y z => ENNReal.toReal_nonneg) (fun y => S.dF_self y.1)
    (fun x y z => S.dF_triangle x.1 y.1 z.1) (fun x y => S.dF_comm x.1 y.1) hε0 hδε
    (fun v => Transports.holderNorm S.L ((S.toDomSeq).sc y.1) U β (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • Dd b U κ v x))
    (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U))
    (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)) hbF hb q₀ y
    (fun w => HDFfac_bound hM hR hme heM hM3 U hq₀ B₀ u₀ hu₀ H₀ hGp₀ hbond₀ hC10 hC1 hC20 hC2 b κ w hy hβ0 hβ1' ζ hZβ
      hZi hζs hζb hζm) hE hsm l qn μ y'
    (by positivity) (by positivity) hμ0 hμ Dω hD



set_option maxHeartbeats 25600000 in
/-- **`thm:walks`(iv) for `𝒟G'_ω𝒟'`, `|ω| = 0`, the Hölder norm of `ζ𝒟F_{□₀}𝒟'λ` in the local form.** -/
theorem walks_Gp_H_DD0 [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM), S.L = L → 3 ≤ S.mM → 2 ≤ e → m0 ≤ m' → 21 * L ≤ S.L ^ (e - m') →
        ∀ (U : Config N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ 1 / 32 →
          18 * (S.L : ℝ) ^ 2 * (α + α₁) ≤ a →
          (∀ (q : (WalkBridge.toScales S hM hR).Idx), (WalkBridge.toDomains S hM hR).InD q →
            SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α₁) →
          ∀ {C1 C2 : ℝ}, 0 ≤ C1 → (∀ x y, |prof x - prof y| ≤ C1 * |x - y|) → 0 ≤ C2 →
            (∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|)) →
            ∀ (b : Bool) (κ : Fin 4) (b' : Bool) (ν : Fin 4) (q₀ : (WalkBridge.toScales S hM hR).Idx)
              (lam : Site (SequenceAverages.N0 S) → Mat) (y y' : Bp S),
              y ∈ ptsB hM hR q₀ → ∀ {F Hl β : ℝ}, 0 ≤ F → 0 ≤ Hl → 0 < β → β ≤ 1 / 2 →
              (∀ x', (S.L : ℝ) ^ (S.toDomSeq).sc y'.1 ≤ (Blocks.dinf x' y'.1 : ℝ) → lam x' = 0) →
              (∀ x', ‖lam x'‖ ≤ F) →
              Transports.holderNorm S.L ((S.toDomSeq).sc y'.1) U β (fun (_ : Unit) => lam) ≤ Hl →
              ∀ (ζ : Site (SequenceAverages.N0 S) → ℝ) {Zβ Zi : ℝ}, 0 ≤ Zβ → 0 ≤ Zi →
              (∀ x, (S.L : ℝ) ^ (S.toDomSeq).sc y.1 ≤ (dinf x y.1 : ℝ) → ζ x = 0) → (∀ x, |ζ x| ≤ Zi) →
              (∀ x x', (Blocks.d1 x x' : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 →
                |ζ x - ζ x'| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ (S.toDomSeq).sc y.1) ^ β) →
              Transports.holderNorm S.L ((S.toDomSeq).sc y.1) U β
                  (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) •
                    Dd b U κ (Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ (Dd b' U ν lam)) x) ≤
                (KHu S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β (Km1 S C1) (Km2 S C1 C2) +
                  12 * S.L * (18 * (S.L : ℝ) ^ 2 * (α + α₁)) * Real.sqrt N *
                    KDu S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 *
                    Real.exp (7 / 8 * dsf0 S * (8 * S.L + 2))) * (Zβ + Zi) * (F + Hl) *
                  Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 y'.1)) := by
  obtain ⟨m0, hm0, a, KoW, CW', ha, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨m0, hm0, a, ha, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 he hm hRe U α α₁ hα hα₁ hsum hsa hsmall C1 C2 hC10 hC1 hC20 hC2
    b κ b' ν q₀ lam y y' hy F Hl β hF hHl0 hβ0 hβ1 hsupp hbd hHl ζ Zβ Zi hZβ hZi hζs hζb hζm
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL hm hRe U α α₁ hα hα₁ hsum hsa (hsmall q hq)
  have hyQ := (mem_ptsB hM hR).1 hy
  have hq := InD_of_ptsQ hM hR hyQ
  by_cases hy'Q : y'.1 ∈ ptsQt hM hR (q := q₀)
  · obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, hbond⟩ := data q₀ hq
    have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      fun x => G.unitary _ (huG x)
    have hFU : Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ (Dd b' U ν lam) =
        FU hM hR hq hme heM U (Dd b' U ν lam) := Ffac_eq_FU hM hR hme heM U hq _
    rw [hFU]
    have h1 := HDFD_fac hM hR hq hme heM hM3 U B u hu H hGp hbond hC10 hC1 hC20 hC2 hyQ hy'Q hF hHl0 hβ0 hβ1 hsupp
      hbd hHl ζ hZβ hZi hζs hζb hζm b κ b' ν
    have hdsf : dsf0 (cubeT hM hR hq hme heM) = dsf0 S := rfl
    rw [hdsf] at h1
    exact h1
  · have hF0 : Ffac (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q₀ (Dd b' U ν lam) = 0 :=
      Ffac_of_hmul_zero hM hR hme heM U q₀ (hmulD_zero_of_not_ptsQt hM hR U y'.2 hy'Q hsupp b' ν)
    rw [hF0]
    have hR0 : 0 ≤ (KHu S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β (Km1 S C1) (Km2 S C1 C2) +
        12 * S.L * (18 * (S.L : ℝ) ^ 2 * (α + α₁)) * Real.sqrt N *
          KDu S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 *
          Real.exp (7 / 8 * dsf0 S * (8 * S.L + 2))) * (Zβ + Zi) * (F + Hl) *
        Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 y'.1)) := by
      obtain ⟨B, u, huG, -, -, -, hGp, H, -, -, hbond⟩ := data q₀ hq
      have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        fun x => G.unitary _ (huG x)
      -- the constant is nonnegative: it bounds the norm of the zero function at any admissible argument
      have hδ0 := dsf0_pos S
      have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
      have hCs : (0 : ℝ) ≤ Csc S N := by unfold Csc; positivity
      have hKH := SFLocal.KH_ge (1 / 2 : ℝ) (by norm_num)
      have hKD := SFLocal.KD_ge (1 / 2 : ℝ) (by norm_num) (by norm_num)
      have hβ1' : β < 1 := by linarith
      have hKHb := SFLocal.KH_ge β hβ1'
      have hKDb := SFLocal.KD_ge β hβ0 hβ1'
      have hCv : 0 ≤ Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
        unfold Cv SFBounds.C2 CTh CF SFLocal.Ksf Csc Summation.ContSeq.c1; positivity
      have hCg : 0 ≤ Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) := by
        unfold Cg Cd SFBounds.C2 CTh CF SFLocal.Ksf SFLocal.Ksfb Csc Summation.ContSeq.c1; positivity
      have hα' : 0 ≤ 18 * (S.L : ℝ) ^ 2 * (α + α₁) := by positivity
      have hC0 : 0 ≤ SFBHyp.C2nd S N 1 (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β :=
        C2nd_nonneg S hδ0.le hCs (by positivity) hα' hβ0 hβ1' 1
      have hNW : 0 ≤ NW S := by unfold NW; positivity
      have hK11 : 0 ≤ KDV1 S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β 1 1 := by unfold KDV1 Lw; positivity
      have hNS := NSf_nonneg S (dsf0 S)
      obtain ⟨hKS1, hKS2⟩ := KS_nonneg S (N := N) (δ := dsf0 S) hα' hβ0 hβ1'
      have hKhb := (hol_consts S (N := N) (δ := dsf0 S) hα' hβ0 hβ1').2
      have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 2) (dsf0 S) := c1_nonneg' S (dsf0 S)
      have hcLw : 0 ≤ cLw S (18 * (S.L : ℝ) ^ 2 * (α + α₁)) (Km1 S C1) := by unfold cLw Km1; positivity
      have hKDu : 0 ≤ KDu S S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β C1 := by unfold KDu Km1; positivity
      have hKHu : 0 ≤ KHu S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α₁)) β (Km1 S C1) (Km2 S C1 C2) := by
        unfold KHu Km1 Km2
        rw [min_eq_left hβ1]
        positivity
      positivity
    refine le_trans (le_of_eq ?_) hR0
    refine le_antisymm ((Transports.holderNorm_le_iff le_rfl).2 fun c x x' γ hne hd hγ => ?_)
      Transports.holderNorm_nonneg
    cases b
    · simp [Dd_false, Dbw, Ad]
    · simp [Dd_true, Dfw, Ad]

end WalkLocal
end CoreLean

end
