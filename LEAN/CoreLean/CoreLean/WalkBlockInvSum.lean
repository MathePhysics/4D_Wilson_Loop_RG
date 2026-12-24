/-
The block inverse at the walk configuration with the summations discharged (BALABAN_CORE.tex, `lem:summation` in the
proof of the statements of `thm:walks` on the block inverse): every sum of `e^{-rd}` in `block_inverse_concrete` is at
a rate at least `δ/8`, `δ = deltaW`, so it is at most `c₁(1, δ/8)` when `r₁(1, δ/8) ≤ RM` (`summation_fine`), for the
given sequence and, with the same numbers (`c1_cubeT`, `r1_cubeT`: they depend on the spacing only), for the local
sequences, whose `RM` is `L^{e-m'}L^{m'}`.

* `r1_cubeT`, `sum_dB_le`, `deltaW_pos`, `block_inverse_concrete_sum`.
-/
module

public import CoreLean.WalkBlockInvConcrete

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

lemma r1_cubeT {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM) (a b : ℝ) :
    ((cubeT hM hR hq hme heM).toContSeq).r1 a b = (S.toContSeq).r1 a b := by
  unfold Summation.ContSeq.r1; rfl

/-- **`lem:summation` in the block norms**: `Σ_z e^{-rd(y, z)} ≤ c₁(1, r)` when `r₁(1, r) ≤ RM`. -/
lemma sum_dB_le (T : SeqDom) {r : ℝ} (hr : 0 < r) (hRM : (T.toContSeq).r1 1 r ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ))
    (y : Bp T) : ∑ z : Bp T, Real.exp (-(r * dB T y z)) ≤ (T.toContSeq).c1 1 r := by
  have h := T.summation_fine one_pos hr hRM y.2
  rw [← Finset.sum_coe_sort (detB T.toDomSeq)] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun z _ => ?_) h
  unfold dB; rw [one_mul]

/-- The common rate is positive when `4 log L/(RM) ≤ (7/8)δ_sf/8`. -/
lemma deltaW_pos (S : SeqDom) (N : ℕ)
    (hεX : 4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * (7 / 8 * dsf0 S / 2) / 2) :
    0 < deltaW S N := by
  have hδ0 := dsf0_pos S
  have hε0 := logRM_nonneg S
  have hκ : 0 < kapdd S := by
    unfold kapdd
    rw [min_eq_left (by linarith)]
    linarith
  unfold deltaW
  exact lt_min (thetaC_pos S N) (lt_min (rhoX_pos S) (lt_min hκ (rhoQ_pos S)))

open scoped Classical in
/-- **The block inverse at the walk configuration**, with the summations discharged. -/
theorem block_inverse_concrete_sum [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∃ m0 : ℕ, 2 ≤ m0 ∧ ∃ a : ℝ, 0 < a ∧ ∃ KoW CW' : ℝ,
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
            -- the local block inverses
            CTd S N (dsf0 S) (18 * (S.L : ℝ) ^ 2 * (α + α')) (etaW S N KoW CW' (18 * (S.L : ℝ) ^ 2 * (α + α'))) *
                (S.toContSeq).c1 (1 / 2) (1 / 32 * dsf0 S) ≤ ((9 / 32) ^ 4 / (864 + 4 * N)) ^ 2 / 4 →
            18 * (S.L : ℝ) ^ 2 * (α + α') * S.L < c →
            -- the transports in `G^c` (`lem:block-average-transports`)
            (∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, Wf S U y x ∈ G.complexified) →
            (∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q),
              ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
                ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq (((cubeT hM hR hq hme heM).toDomSeq).sc y) y,
                  Wf (cubeT hM hR hq hme heM) U y x ∈ G.complexified) →
            -- the parameters of the rates and of the summation
            4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * (7 / 8 * dsf0 S / 2) / 2 →
            2 * (Real.log S.L / ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)) ≤ 1 / 2 * (7 / 8 * dsf0 S) / 2 →
            4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ deltaW S N / 8 →
            4 * (Real.log S.L / ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)) ≤ deltaW S N / 8 →
            (S.toContSeq).r1 1 (deltaW S N / 8) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
            (S.toContSeq).r1 1 (deltaW S N / 8) ≤ ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ) →
            -- the smallness of `R_C`
            48 * (((S.toContSeq).c1 1 (deltaW S N / 8) * (S.L : ℝ) ^ 4 * (bXdd S N ((S.toContSeq).c1 1 (deltaW S N / 8)) * (Real.sqrt N * KcC S N)) *
                Real.exp (-(deltaW S N / 8 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))) +
              (S.toContSeq).c1 1 (deltaW S N / 8) * (S.L : ℝ) ^ 4 *
                ((Real.sqrt N * 2 * ((SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 * Real.sqrt N) *
                  (K2dd S N * 2)) * (Real.sqrt N * KcC S N)) +
              (S.toContSeq).c1 1 (deltaW S N / 8) * (S.L : ℝ) ^ 4 *
                ((bXqC S N ((S.toContSeq).c1 1 (deltaW S N / 8)) * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) * (2 / deltaW S N)) *
                  (Real.sqrt N * KcC S N))) * Real.sqrt N) * (S.toContSeq).c1 1 (deltaW S N / 8) ≤ 1 / 2 →
            IsUnit (Acorner hG U) ∧
              (∀ μ, XgD S hG U (EB hG (Ring.inverse (Acorner hG U) (EB hG μ))) = EB hG μ) ∧
              ∀ μ y, nrmD S (EB hG (Ring.inverse (Acorner hG U) (EB hG μ))) y ≤
                2 * ((48 : ℕ) * (Real.sqrt N * KcC S N) * Real.sqrt N * aB S y ^ (-4 : ℤ)) *
                  (Real.sqrt N * ∑ y', Real.exp (-(deltaW S N / 8 * dB S y y')) * nrmD S μ y')  := by
  obtain ⟨c, hc, m0, hm0, a, ha, KoW, CW', h⟩ := block_inverse_concrete G hGc hG hN hconn L hL
  refine ⟨c, hc, m0, hm0, a, ha, KoW, CW', ?_⟩
  intro S hM hR e m' hme heM hSL hM3 hTor he hm hRe hRM U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hα14 hαc hA''v
    U hU α α' hα hα' hsum hsa hsmall hr716 hr732 hr764 hεR hrT C1 C2 hC10 hC1 hC20 hC2 hsm hsmT hαcT hWc hWcT
    hεX hεT0 hεS hεT hRS hRT hsmallR
  have hδ := deltaW_pos S N hεX
  have hδ8 : 0 < deltaW S N / 8 := div_pos hδ (by norm_num)
  have hWX : deltaW S N ≤ rhoX S := (min_le_right _ _).trans (min_le_left _ _)
  have hWQ : deltaW S N ≤ rhoQ S := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsS : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(deltaW S N / 8 * dB S y z)) ≤ (S.toContSeq).c1 1 (deltaW S N / 8) :=
    fun y => sum_dB_le S hδ8 hRS y
  have hsT : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q)
      (y : Bp (cubeT hM hR hq hme heM)), ∑ z : Bp (cubeT hM hR hq hme heM),
        Real.exp (-(deltaW S N / 8 * dB (cubeT hM hR hq hme heM) y z)) ≤ (S.toContSeq).c1 1 (deltaW S N / 8) := by
    intro q hq y
    have h1 := sum_dB_le (cubeT hM hR hq hme heM) hδ8 (by rw [r1_cubeT]; exact hRT) y
    rwa [c1_cubeT] at h1
  have hrX : deltaW S N / 8 ≤ 1 / 2 * (7 / 8 * dsf0 S / 2) / 2 := by
    have : rhoX S = (1 - 1 / 2) * (7 / 8 * dsf0 S / 2) := rfl
    linarith only [hWX, this, hδ]
  have hrQ : deltaW S N / 8 ≤ 1 / 2 * (7 / 8 * dsf0 S) / 2 := by
    have : rhoQ S = (1 - 1 / 2) * (7 / 8 * dsf0 S) := rfl
    linarith only [hWQ, this, hδ]
  have hsX : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * (7 / 8 * dsf0 S / 2) / 2 * dB S y z)) ≤
      (S.toContSeq).c1 1 (deltaW S N / 8) := fun y =>
    (sum_exp_rate_le _ (fun z => dB_nonneg S y z) hrX).trans (hsS y)
  have hsT0 : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q)
      (y : Bp (cubeT hM hR hq hme heM)), ∑ z : Bp (cubeT hM hR hq hme heM),
        Real.exp (-(1 / 2 * (7 / 8 * dsf0 S) / 2 * dB (cubeT hM hR hq hme heM) y z)) ≤
          (S.toContSeq).c1 1 (deltaW S N / 8) := fun q hq y =>
    (sum_exp_rate_le _ (fun z => dB_nonneg _ y z) hrQ).trans (hsT q hq y)
  have hC0 : 0 ≤ (S.toContSeq).c1 1 (deltaW S N / 8) :=
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsS ⟨_, bc_mem_detB S 0⟩)
  exact h S hM hR hme heM hSL hM3 hTor he hm hRe hRM U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hα14 hαc hA''v
    U hU α α' hα hα' hsum hsa hsmall hr716 hr732 hr764 hεR hrT hC10 hC1 hC20 hC2 hsm hsmT hαcT hWc hWcT
    (cX := (S.toContSeq).c1 1 (deltaW S N / 8)) (cS := (S.toContSeq).c1 1 (deltaW S N / 8))
    (cT := (S.toContSeq).c1 1 (deltaW S N / 8)) hC0 hεX hsX hεT0 hsT0 hεS hεT hsS hsT hsmallR

end WalkLocal
end CoreLean

end
