/-
`lem:domain-difference`(iii) of BALABAN_CORE.tex on the fine model, the bound of `(G'^2 - G'^2_□)g` at the walk
configuration (the setting of `domain_diff_iii_val`, with the summation at the rate `(7/64)δ`, `2 log L/(RM) ≤ (7/32)δ`,
and `r₁(7/32, δ) ≤ L^e = R₀M₀`): `G'^2 - G'^2_□ = G'(G' - G'_□) + (G' - G'_□)G'_□`; the first term by `chain_pow_bound`
with the bound of `(G' - G'_□)g` at every point of `𝐁` (`diff_value_of`), the second by `diff_value_of` with the source
`G'_□g` and the local bound of `G'^2_□g` (`local_value_sq`).

* `domain_diff_iii_sq`.
-/
module

public import CoreLean.WalkChainPow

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
/-- **`lem:domain-difference`(iii), the bound of `(G'^2 - G'^2_□)g`, at the walk configuration.** -/
theorem domain_diff_iii_sq [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧
      ∀ (S : SeqDom) (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
        (heM : e + 1 ≤ S.mM), S.L = L → 3 ≤ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m0 ≤ m' →
        21 * L ≤ S.L ^ (e - m') → 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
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
          (S.toContSeq).r1 (7 / 64) (dsf0 S) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
          2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 7 / 8 * dsf0 S / 2 / 2 →
          (S.toContSeq).r1 (7 / 32) (dsf0 S) ≤ ((S.L ^ e : ℕ) : ℝ) →
          ∀ {C1 C2 : ℝ}, 0 ≤ C1 → (∀ x y, |prof x - prof y| ≤ C1 * |x - y|) → 0 ≤ C2 →
            (∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C2 * (|a| * |b|)) →
            48 * (Cw S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α')) C1 C2 / (S.L : ℝ) ^ S.mM) *
              (S.toContSeq).c1 (7 / 16) (dsf0 S) ≤ 1 / 2 →
            ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q)
              (g : Site (SequenceAverages.N0 S) → Mat) {y' : Site (SequenceAverages.N0 S)}, y' ∈ detB S.toDomSeq →
              dist (S.ef y') (cubeC hM hR (q := q)) ≤ 2 * sM S q.1 → ∀ {gs : ℝ}, 0 ≤ gs →
              (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
              ∀ (y : Bp S) {x : Site (SequenceAverages.N0 S)}, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 →
                ‖(Ring.inverse (DeltaC S U) (Ring.inverse (DeltaC S U) g) -
                    @id (Site (SequenceAverages.N0 S) → Mat)
                      (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) g))) x‖ ≤
                  96 * (48 * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))) *
                    (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) *
                    ((96 * (48 * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))) * (32 * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (6 * (7 / 8 * dsf0 S)) * gs) * Real.exp (-((7 / 8 * dsf0 S - 7 / 8 * dsf0 S / 2) * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) * (S.toContSeq).c1 (7 / 32) (dsf0 S))) * (S.L : ℝ) ^ 2 *
                      (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * (S.toContSeq).c1 (7 / 64) (dsf0 S) *
                      Real.exp (-(7 / 8 * dsf0 S / 2 / 4 * S.dF y.1 y'))) +
                  96 * (48 * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))) *
                    (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) *
                    (32 * (((Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) ^ 2 * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) * (S.toContSeq).c1 (7 / 32) (dsf0 S)) * Real.exp (6 * (21 / 32 * dsf0 S)) * gs) *
                      Real.exp (-((21 / 32 * dsf0 S - 7 / 8 * dsf0 S / 2) *
                        ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) *
                      Real.exp (-(7 / 8 * dsf0 S / 2 / 2 * S.dF y.1 y')) * (S.toContSeq).c1 (7 / 32) (dsf0 S)) := by
  obtain ⟨cW, hcW, hWb⟩ := Wf_bounds_wide ((L - 1) / 2) (by omega) G hGc hN
  obtain ⟨cL, hcL, hWl⟩ := Wlev_bounds_wide ((L - 1) / 2) (by omega) G hGc hN
  obtain ⟨m0K, hm0K, aK, haK, hKer⟩ := Gp_ker G hGc hG hN hconn L hL
  obtain ⟨m0C, hm0C, aC, KoW, CW', haC, hcube⟩ := cube_fine_ops_U G hGc hG hN hconn L hL
  refine ⟨min cW cL, lt_min hcW hcL, max m0K m0C, le_max_of_le_left hm0K, min aK aC, lt_min haK haC, ?_⟩
  intro S hM hR e m' hme heM hSL hM3 hTor he hm hRe hRM U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hα14 hαc hA''v
    U hU α α' hα hα' hsum hsa hsmall hr716 hr732 hr764 hεR hrT C1 C2 hC10 hC1 hC20 hC2 hsm q hq g y' hy'B hy'c gs hgs hgsupp hgb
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
  obtain ⟨B, u, huG, -, -, hK, hGp, H, -, -, -⟩ := data q hq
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
  have hw := local_value hM hR hq hme heM hM3 U B u hu H hGp g hy'B hy'c hgs hgsupp hgb
  have hdsf : dsf0 (cubeT hM hR hq hme heM) = dsf0 S := rfl
  rw [hdsf] at hw
  have hsc' : (S.toDomSeq).sc y' ≤ (q.1 : ℕ) + 1 := sc_le_of_near hM hR hq (by
    have := sM_pos (S := S) q.1; linarith)
  -- the bound of `(G' - G'_□)g` at every point of `𝐁`
  have hval : ∀ (y'' : Bp S) {x : Site (SequenceAverages.N0 S)},
      x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y''.1) y''.1 →
      ‖(Ring.inverse (DeltaC S U) g - @id (Site (SequenceAverages.N0 S) → Mat) (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) g)) x‖ ≤
        96 * (48 * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))) * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y''.1) *
          (32 * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (6 * (7 / 8 * dsf0 S)) * gs) * Real.exp (-((7 / 8 * dsf0 S - 7 / 8 * dsf0 S / 2) * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) *
            Real.exp (-(7 / 8 * dsf0 S / 2 / 2 * S.dF y''.1 y')) * (S.toContSeq).c1 (7 / 32) (dsf0 S)) := by
    intro y'' x hx
    exact diff_value_of hM hR hq hme heM U hUb hWS hWT hK hΔ (by positivity) (by positivity) hGk hsum732
      (fun z => dF_bc_le S z) (fun z => dF_bcT_le hM hR hq hme heM z)
      (fun z μ => ⟨(dF_nbr_le hRM2 z μ).1.trans (by norm_num), (dF_nbr_le hRM2 z μ).2.trans (by norm_num)⟩)
      (by omega) g (fun x hx => hgsupp x fun hxB => hx (blk_near_cubeD hM hR hq hme heM hy'c hxB))
      hy'c hsc' (mul_nonneg (Real.sqrt_nonneg _) (by
        have h := (consts_nonneg (N := N) H).1
        rw [hdsf] at h
        exact h)) hgs (by linarith) hw y'' hx
  have hc732 : 0 ≤ (S.toContSeq).c1 (7 / 32) (dsf0 S) := by unfold Summation.ContSeq.c1; positivity
  have hKa : 0 ≤ (96 * (48 * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))) * (32 * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (6 * (7 / 8 * dsf0 S)) * gs) * Real.exp (-((7 / 8 * dsf0 S - 7 / 8 * dsf0 S / 2) * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) * (S.toContSeq).c1 (7 / 32) (dsf0 S))) :=
    mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le) hc732)
  have hh : ∀ y'' : Bp S,
      nrmB S (Ring.inverse (DeltaC S U) g - @id (Site (SequenceAverages.N0 S) → Mat) (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) g)) y'' ≤
        (96 * (48 * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))) * (32 * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) * Real.exp (6 * (7 / 8 * dsf0 S)) * gs) * Real.exp (-((7 / 8 * dsf0 S - 7 / 8 * dsf0 S / 2) * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) * (S.toContSeq).c1 (7 / 32) (dsf0 S))) * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y''.1) * Real.exp (-(7 / 8 * dsf0 S / 2 / 2 * S.dF y''.1 y')) := by
    intro y''
    refine nrmB_le_of (by positivity) fun x hx => (hval y'' hx).trans (le_of_eq ?_)
    ring
  -- `lem:distance`(ii) for the spacing at `y''`
  have hpow : ∀ y y'' : Bp S, (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y''.1) ≤
      (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) *
        Real.exp (2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * S.dF y.1 y''.1) := by
    intro y y''
    have h1 := (pow_sc_le_dF S y.1 y''.1).1
    have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y''.1 := by positivity
    calc (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y''.1) = ((S.L : ℝ) ^ (S.toDomSeq).sc y''.1) ^ 2 := by rw [pow_mul']
      _ ≤ (S.L * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 *
            Real.exp (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) * S.dF y.1 y''.1)) ^ 2 :=
          pow_le_pow_left₀ h0 h1 2
      _ = (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) *
            Real.exp (2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) * S.dF y.1 y''.1) := by
          rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← pow_mul']
          congr 2
          push_cast; ring
  have hsum764 : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(7 / 8 * dsf0 S / 2 / 4 * S.dF y.1 z.1)) ≤
      (S.toContSeq).c1 (7 / 64) (dsf0 S) := fun y => by
    have e : ∀ z : Bp S, Real.exp (-(7 / 8 * dsf0 S / 2 / 4 * S.dF y.1 z.1)) =
        Real.exp (-(7 / 64 * dsf0 S * S.dF y.1 z.1)) := fun z => by congr 1; ring
    simp only [e]
    rw [Finset.sum_coe_sort (detB S.toDomSeq) (fun z => Real.exp (-(7 / 64 * dsf0 S * S.dF y.1 z)))]
    exact S.summation_fine (by norm_num) hδ0 hr764 y.2
  have hεpos : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) (by positivity)
  have hA := chain_pow_bound (fun μ => Ring.inverse (DeltaC S U) μ) (by positivity) (by positivity)
    hεpos hεR hKa hGk hpow hsum764 _ hh y
  -- the second term: the source `G'_□g` and the local bound of `G'^2_□g`
  have hRMT : (((cubeT hM hR hq hme heM).R * (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ) =
      ((S.L ^ e : ℕ) : ℝ) := by
    have : (cubeT hM hR hq hme heM).R * (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM = S.L ^ e := by
      show S.L ^ (e - m') * S.L ^ m' = S.L ^ e
      rw [← pow_add]; congr 1; omega
    rw [this]
  have hw2 := local_value_sq hM hR hq hme heM hM3 U B u hu H hGp g hy'B hy'c hgs hgsupp hgb
    (by rw [hRMT, hdsf]; exact hrT)
  rw [hdsf] at hw2
  have hgw : ∀ z, z ∉ cubeD (S := S) hM hR hq hme heM → (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) g) z = 0 := fun z hz => by
    have e1 : (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) g) z = piD (N := N) (n := SequenceAverages.N0 S) (cubeD (S := S) hM hR hq hme heM)
        (Ring.inverse (CompressedInverse.ckern (piD (cubeD (S := S) hM hR hq hme heM))
          (DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U))) g) z := rfl
    rw [e1]
    exact (piD_apply (N := N) (n := SequenceAverages.N0 S) _ _ z).trans (if_neg hz)
  have hB := diff_value_of hM hR hq hme heM U hUb hWS hWT hK hΔ (by positivity) (by positivity) hGk hsum732
    (fun z => dF_bc_le S z) (fun z => dF_bcT_le hM hR hq hme heM z)
    (fun z μ => ⟨(dF_nbr_le hRM2 z μ).1.trans (by norm_num), (dF_nbr_le hRM2 z μ).2.trans (by norm_num)⟩)
    (by omega) (@id (Site (SequenceAverages.N0 S) → Mat) (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) g)) hgw hy'c hsc'
    (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (by unfold Summation.ContSeq.c1; positivity)) hgs
    (by linarith) hw2 y hx
  -- `G'^2 - G'^2_□ = G'(G' - G'_□) + (G' - G'_□)G'_□`
  have hsplit : (Ring.inverse (DeltaC S U) (Ring.inverse (DeltaC S U) g) -
      @id (Site (SequenceAverages.N0 S) → Mat) ((Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) g)))) =
      Ring.inverse (DeltaC S U) (Ring.inverse (DeltaC S U) g - @id (Site (SequenceAverages.N0 S) → Mat) (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) g)) +
      (Ring.inverse (DeltaC S U) (@id (Site (SequenceAverages.N0 S) → Mat) (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) g)) -
        @id (Site (SequenceAverages.N0 S) → Mat) ((Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) g)))) := by
    rw [map_sub]; abel
  rw [hsplit, Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add ((norm_le_nrmB _ y hx).trans hA) hB)

end WalkLocal
end CoreLean

end
