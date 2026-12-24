/-
`lem:domain-difference`(iii) of BALABAN_CORE.tex on the fine model, the bound of `(G' - G'_□)𝒟g`, `𝒟 = D_{𝐔,κ}` or
`D^*_{𝐔,κ}`, at the walk configuration (the setting of `domain_diff_iii_val`, and `L^e = R₀M₀` with
`log L/(R₀M₀) ≤ (7/32)δ`): `diff_value_of` with the source `𝒟g`, which vanishes outside `Ω_D^□` (`Dd_zero_out`), and
the local bound `|(G'_□𝒟g)(z')| ≤ B a^□(z')²·La_{j(y')}⁻¹e^{-((7/8)δ - (7/32)δ)d(y^□(z'), y')}g_s` (`local_value_D`,
the factor `a^□(z')⁻¹` compensated by the local distance). The bound carries `a_{j(y)}²a_{j(y')}⁻¹` and the gain
`e^{-(7/32)δ(M/L³ - 2)}`.

* `blk_nbr_cubeD`, `Dd_zero_out`, `domain_diff_iii_Dsrc`.
-/
module

public import CoreLean.WalkLocalValueD

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

include hq in
/-- **A site next to the block of a point within `2Ma_j` of the centre lies in `Ω_D^□`.** -/
lemma blk_nbr_cubeD {y' x x' : Site (SequenceAverages.N0 S)}
    (hy'c : dist (S.ef y') (cubeC hM hR (q := q)) ≤ 2 * sM S q.1)
    (hx' : x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc y') y') (hd : dist (S.ef x) (S.ef x') ≤ eta S.L S.k) :
    x ∈ cubeD (S := S) hM hR hq hme heM := by
  have heta := eta_pos (k := S.k) S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsMpos := sM_pos (S := S) q.1
  have hsc' : (S.toDomSeq).sc y' ≤ (q.1 : ℕ) + 1 := sc_le_of_near hM hR hq (by linarith)
  have hdx := dist_blk_le hx'
  have hp1 : (1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y' := one_le_pow₀ (by linarith)
  have hpow : (S.L : ℝ) ^ (S.toDomSeq).sc y' * eta S.L S.k ≤ sM S q.1 := by
    have h1 : (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
      pow_le_pow_right₀ (by linarith) hsc'
    have h2 : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by
      rw [pow_succ, mul_comm]
      have hm1 : 1 ≤ S.mM := by
        by_contra h0; push_neg at h0
        have : S.mM = 0 := by omega
        rw [this, pow_zero] at hM; omega
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by omega)) (by positivity)
    have e : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
      simp only [sM, sp]; push_cast; ring
    rw [e]; exact mul_le_mul_of_nonneg_right (h1.trans h2) heta.le
  have heta1 : eta S.L S.k ≤ sM S q.1 := le_trans (le_mul_of_one_le_left heta.le hp1) hpow
  have hnear : dist (S.ef x) (cubeC hM hR (q := q)) ≤ 4 * sM S q.1 := by
    have h1 := dist_triangle (S.ef x) (S.ef x') (cubeC hM hR (q := q))
    have h2 := dist_triangle (S.ef x') (S.ef y') (cubeC hM hR (q := q))
    linarith
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ (cubeLoc hM hR hme heM (r := 0) hq).ρ 0
  have : (cubeLoc hM hR hme heM (r := 0) hq).ρ 0 = (5 + (0 : ℕ) : ℝ) * sM S q.1 + 2 * ((S.L ^ e : ℕ) : ℝ) *
      ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i := rfl
  rw [this]
  have h0 : 0 ≤ 2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico 0 (q.1 : ℕ), sp S.L S.k i :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (Lattices.sp_pos (k := S.k) S.Lpos i).le)
  push_cast at h0 ⊢
  linarith

include hq in
/-- **`𝒟g` vanishes outside `Ω_D^□`** for `g` supported in the block of a point within `2Ma_j` of the centre. -/
lemma Dd_zero_out (U : Config N (SequenceAverages.N0 S)) (g : Site (SequenceAverages.N0 S) → Mat)
    {y' : Site (SequenceAverages.N0 S)} (hy'c : dist (S.ef y') (cubeC hM hR (q := q)) ≤ 2 * sM S q.1)
    (hgsupp : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → g x = 0) (b : Bool) (κ : Fin 4) :
    ∀ x, x ∉ cubeD (S := S) hM hR hq hme heM → Dd b U κ g x = 0 := by
  intro x hx
  have hsp : sp S.L S.k 0 = eta S.L S.k := by simp [sp]
  have hg0 : g x = 0 := hgsupp x fun hxB => hx (blk_near_cubeD hM hR hq hme heM hy'c hxB)
  cases b
  · rw [Dd_false]
    have hg1 : g (x - unit _ κ) = 0 := hgsupp _ fun hxB => hx (blk_nbr_cubeD hM hR hq hme heM hy'c hxB (by
      have e : S.ef x = S.bend 0 (S.ef (x - unit _ κ)) κ := by
        rw [← ef_add_unit S (x - unit _ κ) κ, sub_add_cancel]
      rw [e, dist_comm, ← hsp]; exact S.dist_bend 0 _ κ))
    simp only [Dbw, hg0, hg1, Ad, mul_zero, zero_mul, sub_zero, smul_zero]
  · rw [Dd_true]
    have hg1 : g (x + unit _ κ) = 0 := hgsupp _ fun hxB => hx (blk_nbr_cubeD hM hR hq hme heM hy'c hxB (by
      rw [ef_add_unit S x κ, ← hsp]; exact S.dist_bend 0 _ κ))
    simp only [Dfw, hg0, hg1, Ad, mul_zero, zero_mul, sub_zero, smul_zero]
/-- **`lem:domain-difference`(iii), the bound of `(G' - G'_□)𝒟g`, at the walk configuration**, `𝒟 = D_{𝐔,κ}` or
`D^*_{𝐔,κ}`. -/
theorem domain_diff_iii_Dsrc [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM), S.L = L → 3 ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m0 ≤ m' →
        21 * L ≤ S.L ^ (e - m') → Real.log S.L / ((S.L ^ e : ℕ) : ℝ) ≤ 7 / 32 * dsf0 S →
        21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
        ∀ (U0 : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ → (S.toDomSeq).RegWide G S.mM U0 α₀ Set.univ →
        (∀ μ x, U0 μ x ∈ G.carrier) → (S.L : ℝ) ^ 5 * (S.L : ℝ) ^ S.mM * α₀ ≤ c →
        ∀ (A'' : Fin 4 → Site (SequenceAverages.N0 S) → Mat), (∀ μ x, A'' μ x ∈ G.lieC) →
        ∀ α₁ : ℝ, 0 ≤ α₁ → α₁ ≤ 1 / 4 → α₁ * S.L < c →
        (∀ i μ x, S.ef x ∈ S.Ω i → S.ef (x + unit _ μ) ∈ S.Ω i → (S.L : ℝ) ^ i * ‖A'' μ x‖ ≤ α₁) →
        ∀ U : Config N (SequenceAverages.N0 S), (∀ μ x, U μ x = expU (Complex.I • A'' μ x) * U0 μ x) →
        ∀ (α α' : ℝ), 0 ≤ α → 0 ≤ α' → α + α' ≤ 1 / 32 → 18 * (S.L : ℝ) ^ 2 * (α + α') ≤ a →
          (∀ (q : (WalkBridge.toScales S hM hR).Idx), (WalkBridge.toDomains S hM hR).InD q →
            SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α α') →
          (S.toContSeq).r1 (7 / 16) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          (S.toContSeq).r1 (7 / 32) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          ∀ {C1 C2 : ℝ}, 0 ≤ C1 → (∀ x y, |prof x - prof y| ≤ C1 * |x - y|) → 0 ≤ C2 →
            (∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|)) →
            48 * (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α')) C1 C2 / (S.L : ℝ) ^ S.mM) *
              (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2 →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) (b : Bool) (κ : Fin 4)
              (g : Site (SequenceAverages.N0 S) → Mat) {y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq →
              dist (S.ef y') (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 → ∀ {gs : ℝ}, 0 ≤ gs →
              (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
              ∀ (y : Bp S) {x : Site (SequenceAverages.N0 S)}, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 →
                ‖(Ring.inverse (DeltaC S U) (Dd b U κ g) -
                    @id (Site (SequenceAverages.N0 S) → Mat)
                      (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
                        (cubeD (S := S) hM hR hq hme heM) (Dd b U κ g))) x‖ ≤
                  96 * (48 * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))) *
                    (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) *
                    (32 * (Real.sqrt N * (8 * Real.exp (7 / 8 * dsf0 S * (S.L + 2)) *
                          Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) *
                        (S.L * ((S.L : ℝ) ^ (S.toDomSeq).sc y')⁻¹) *
                        Real.exp (6 * (7 / 8 * dsf0 S - 7 / 32 * dsf0 S)) * gs) *
                      Real.exp (-((7 / 8 * dsf0 S - 7 / 32 * dsf0 S - 7 / 8 * dsf0 S / 2) *
                        ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) *
                      Real.exp (-(7 / 8 * dsf0 S / 2 / 2 * S.dF y.1 y')) * (S.toContSeq).c1 (7 / 32) (dsf0 S)) := by
  obtain ⟨cW, hcW, hWb⟩ := Wf_bounds_wide ((L - 1) / 2) (by omega) G hGc hN
  obtain ⟨cL, hcL, hWl⟩ := Wlev_bounds_wide ((L - 1) / 2) (by omega) G hGc hN
  obtain ⟨m0K, hm0K, aK, haK, hKer⟩ := Gp_ker G hGc hG hN hconn L hL
  obtain ⟨m0C, hm0C, aC, KoW, CW', haC, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨min cW cL, lt_min hcW hcL, max m0K m0C, le_max_of_le_left hm0K, min aK aC, lt_min haK haC, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 hTor he hm hRe hlogT hRM U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hα14 hαc hA''v
    U hU α α' hα hα' hsum hsa hsmall hr716 hr732 C1 C2 hC10 hC1 hC20 hC2 hsm q hq b κ g y' hy'B hy'c gs hgs hgsupp hgb
    y x hx
  have hL3 : 3 ≤ S.L := hSL ▸ hL
  have hmT : 2 ≤ S.mT := by
    by_contra hc'
    push_neg at hc'
    have : S.L ^ S.mT ≤ S.L ^ S.mM := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hhS : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hSL]
  have hn : ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l := by
    intro l
    have hLe := SequenceAverages.L_eq S
    unfold MultiscaleAverages.nn
    rw [← hLe]
    have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - l)) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  have hUe : U = AverageHolo.moveC U0 A'' := funext fun μ => funext fun x => hU μ x
  have hLR : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM2 : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hLR
    nlinarith
  -- the transports
  have hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := fun y hy x hx Z => by
    rw [hUe]
    exact hWb S hhS hRM hn hGG U0 α₀ hα0 hreg hU0G (hαs.trans (min_le_left _ _)) A'' hA''c α₁ hα₁ hA''v
      (hαc.trans_le (min_le_left _ _)) y hy x hx Z
  have hWT := WfT_bounds_of hM hR hq hme heM U (fun j y hlat hjk hyΩ x Z => by
    rw [hUe]
    exact hWl S hhS hRM hn hGG U0 α₀ hα0 hreg hU0G (hαs.trans (min_le_right _ _)) A'' hA''c α₁ hα₁ hA''v
      (hαc.trans_le (min_le_right _ _)) j y hlat hjk hyΩ x Z)
  have hUb : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := fun μ x Z => by
    rw [hU μ x]
    have hA : ‖A'' μ x‖ ≤ 1 / 4 := by
      have h0 := hA''v 0 μ x (by rw [S.Ω_zero]; trivial) (by rw [S.Ω_zero]; trivial)
      rw [pow_zero, one_mul] at h0
      linarith
    exact Ad_bond_le (G.unitary _ (hU0G μ x)) hA Z
  -- the data of the cubes
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM (r := 0) hq (by norm_num) he hSL ((le_max_right _ _).trans hm) hRe U α α' hα hα' hsum
      (hsa.trans (min_le_right _ _)) (hsmall q hq)
  obtain ⟨B, u, huG, -, -, hK, hGp, H, -, -, hbond⟩ := data q hq
  have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
    fun x => G.unitary _ (huG x)
  -- the invertibility of `Δ'_𝖺(𝐔)`
  have hδ0 := dsf0_pos S
  have hδ' : 0 < 7 / 8 * dsf0 S := by positivity
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hKH := SFLocal.KH_ge (1 / 2 : ℝ) (by norm_num)
  have hKD := SFLocal.KD_ge (1 / 2 : ℝ) (by norm_num) (by norm_num)
  have hCv : 0 ≤ Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
    unfold Cv SFBounds.C2 CTh CF SFLocal.Ksf Csc Summation.ContSeq.c1
    positivity
  have hCg : 0 ≤ Cg S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) (18 * (S.L : ℝ) ^ 2 * (α + α')) := by
    unfold Cg Cd SFBounds.C2 CTh CF SFLocal.Ksf SFLocal.Ksfb Csc Summation.ContSeq.c1
    positivity
  have hCD := CDel_nonneg (N := N) S hδ0 hCv
  have hC3 : (0 : ℝ) ≤ max C1 3 := le_max_of_le_right (by norm_num)
  have hb : 0 ≤ Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α')) C1 C2 / (S.L : ℝ) ^ S.mM := by
    unfold Cw
    positivity
  have hc : 0 ≤ (S.toContSeq).c1 (7 / 16) (dsf0 S) := by
    unfold Summation.ContSeq.c1
    positivity
  have hE : ∀ q, FBound (nrmB S) (fun y z => S.dF y.1 z.1) (7 / 8 * dsf0 S)
      (Efac (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U) q) (ptsB hM hR q)
      (fun _ => Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α')) C1 C2 / (S.L : ℝ) ^ S.mM) := fun q μ y => by
    by_cases hq : (WalkBridge.toDomains S hM hR).InD q
    · obtain ⟨B, u, huG, -, -, -, hGp, H, hDl, hDg, -⟩ := data q hq
      have hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        fun x => G.unitary _ (huG x)
      exact ⟨fun hy => Efac_vanish hM hR hme heM U q μ hy,
        fun hy => Efac_bound hM hR hme heM hM3 U hq B u hu H hGp hDl hDg hC10 hC1 hC20 hC2 μ hy⟩
    · exact ⟨fun hy => Efac_vanish hM hR hme heM U q μ hy,
        fun hy => absurd (InD_of_ptsQ hM hR ((mem_ptsB hM hR).1 hy)) hq⟩
  have hsm1 := hsum_inst S hr716
  have hsumδ : ∀ y : Bp S, ∑ y' : Bp S, Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 y'.1)) ≤
      (S.toContSeq).c1 (7 / 16) (dsf0 S) := fun y =>
    (Finset.sum_le_sum fun y' _ => Real.exp_le_exp.mpr (by
      have h1 : (0 : ℝ) ≤ S.dF y.1 y'.1 := ENNReal.toReal_nonneg
      have h2 := mul_nonneg hδ0.le h1
      linarith)).trans (hsm1 y)
  have hRn := remainder_norm_le (nrmB S) (fun v y => nrmB_nonneg v y) (fun v y => nrmB_le v y)
    (fun v C hC h => norm_le_of_nrmB v C hC h) (fun g y => nrmB_sum_le Finset.univ g y) (ptsB hM hR)
    (fun y z => S.dF y.1 z.1) (7 / 8 * dsf0 S) (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)
    hb hE (fun y => card_ptsB_le hM hR hM3 y) hsumδ hc
  have hΔ : IsUnit (DeltaC S U) :=
    (series (DeltaC S U) (fun q => hC (hW S hM hR q)) (GC hM hR hme heM U)
      (fun q => hloc_inst hM hR hme heM U q fun hq => (data q hq).choose_spec.choose_spec.2.2.2.1)
      (hpart_inst hM hR) (lt_of_le_of_lt hRn (by linarith))).1
  -- the block bound of `G'`
  have hGk : ∀ (μ : Site (SequenceAverages.N0 S) → Mat) (y : Bp S),
      nrmB S (Ring.inverse (DeltaC S U) μ) y ≤
        96 * (48 * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))) *
          (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) *
          ∑ y' : Bp S, Real.exp (-(7 / 8 * dsf0 S / 2 * S.dF y.1 y'.1)) * nrmB S μ y' := fun μ y =>
    (hKer S hM hR hme heM hSL hM3 he ((le_max_left _ _).trans hm) hRe U α α' hα hα' hsum
      (hsa.trans (min_le_left _ _)) hsmall hr716 hC10 hC1 hC20 hC2 hsm μ y).trans (le_of_eq (by ring))
  -- the summation at the rate `(7/32)δ`
  have hsum732 : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S / 2 / 2 * S.dF y.1 z.1)) ≤
      (S.toContSeq).c1 (7 / 32) (dsf0 S) := fun y => by
    have e : ∀ z : Bp S, Real.exp (-(7 / 8 * dsf0 S / 2 / 2 * S.dF y.1 z.1)) =
        Real.exp (-(7 / 32 * dsf0 S * S.dF y.1 z.1)) := fun z => by congr 1; ring
    simp only [e]
    rw [Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-(7 / 32 * dsf0 S * S.dF y.1 z)))]
    exact S.summation_fine (by norm_num) hδ0 hr732 y.2
  -- the local bound of `G'_□g`
  have hRMT : (((cubeT hM hR hq hme heM).R * (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ) =
      ((S.L ^ e : ℕ) : ℝ) := by
    have : (cubeT hM hR hq hme heM).R * (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM = S.L ^ e := by
      show S.L ^ (e - m') * S.L ^ m' = S.L ^ e
      rw [← pow_add]; congr 1; omega
    rw [this]
  have hdsf : dsf0 (cubeT hM hR hq hme heM) = dsf0 S := rfl
  have hw := local_value_D hM hR hq hme heM hM3 U B u hu H hGp hbond g hy'B hy'c hgs hgsupp hgb
    (ε := 7 / 32 * dsf0 S) (by rw [hRMT]; exact hlogT)
    (by show 7 / 32 * dsf0 S ≤ 7 / 8 * dsf0 S; linarith) b κ
  rw [hdsf] at hw
  have hDd := Dd_zero_out hM hR hq hme heM U g hy'c hgsupp b κ
  have hsc' : (S.toDomSeq).sc y' ≤ (q.1 : ℕ) + 1 := sc_le_of_near hM hR hq (by
    have := sM_pos (S := S) q.1; linarith)
  exact diff_value_of hM hR hq hme heM U hUb hWS hWT hK hΔ (by positivity) (by positivity) hGk hsum732
    (fun z => dF_bc_le S z) (fun z => dF_bcT_le hM hR hq hme heM z)
    (fun z μ => ⟨(dF_nbr_le hRM2 z μ).1.trans (by norm_num), (dF_nbr_le hRM2 z μ).2.trans (by norm_num)⟩)
    (by omega) (Dd b U κ g) hDd
    hy'c hsc' (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by
      have h := (consts_nonneg (N := N) H).1
      rw [hdsf] at h
      have h8 : (0 : ℝ) ≤ 8 * Real.exp (7 / 8 * dsf0 S * ((cubeT hM hR hq hme heM).L + 2)) := by positivity
      exact mul_nonneg h8 h)) (by positivity)) hgs (by linarith) hw y hx

end WalkLocal
end CoreLean

end
