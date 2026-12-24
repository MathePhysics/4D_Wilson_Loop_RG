/-
The block inverse at the walk configuration (BALABAN_CORE.tex, the statements of `thm:walks` on the block inverse:
"`Q'G'^2Q'^*` is invertible, and its inverse has the block bound `(96B_sf, -4, δ/32)`"), instantiated: at the walk
configuration `𝐔 = e^{iA''}U₀` under the hypotheses of `domain_diff_iii_sq`, with the smallness of the local block
inverses (`cube_inputs`) and of the remainder `R_C`, the corner `A' = XE + 1 - E` is invertible, `C = EA'^{-1}E` is a
right inverse of `X = Q'G'^2Q'^*` on the data, and `C` has the block bound `(2·48√NK_c·√N·√N, -4, δ/8)`, with
`K_c = KcC`, `δ = min{θ_C, ρ_X, κ, ρ_□}` (`deltaW`). The inputs: `domain_diff_iii_sq` through `hsq_of_two` (the middle
part), `Gp_ker` with `X_kernel` (the far part), `Gp_unit` and `pi_facts_univ` (the commutation of `π_𝔤` with `G'`),
`cube_inputs` (per cube: the local invertibility, the local kernels, `X_□`), `Wf_bounds_wide`, `Wlev_bounds_wide` (the
transports), and `block_inverse_parts`. Named inputs, as in `Gp_walks`: the transports of the given and of the local
sequences lie in `G^c` (`lem:block-average-transports`); the summation constants are hypotheses (`summation` gives them
from `r₁ ≤ RM`).

* `Pdd`, `Qdd`, `K2dd`, `kapdd`, `rhoX`, `rhoQ`, `deltaW`, `bXdd`, and their signs; `block_inverse_concrete`.
-/
module

public import CoreLean.WalkCubeInputs
public import CoreLean.WalkGpUnit
public import CoreLean.WalkHsq
public import CoreLean.WalkDomDiffSq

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

/-- `96·48√N C_v`, the constant of the block bound of `G'`. -/
abbrev BGdd (S : SeqDom) (N : ℕ) : ℝ := 96 * (48 * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)))

/-- The constant of the first term of `domain_diff_iii_sq`. -/
def Pdd (S : SeqDom) (N : ℕ) : ℝ :=
  BGdd S N * (BGdd S N * (32 * (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) *
    Real.exp (6 * (7 / 8 * dsf0 S)))) *
    Real.exp (-((7 / 8 * dsf0 S - 7 / 8 * dsf0 S / 2) * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) *
    (S.toContSeq).c1 (7 / 32) (dsf0 S)) * (S.L : ℝ) ^ 2 * (S.toContSeq).c1 (7 / 64) (dsf0 S)

/-- The constant of the second term of `domain_diff_iii_sq`. -/
def Qdd (S : SeqDom) (N : ℕ) : ℝ :=
  BGdd S N * (32 * ((Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4)) ^ 2 *
    (S.toContSeq).c1 (7 / 32) (dsf0 S)) * Real.exp (6 * (21 / 32 * dsf0 S))) *
    Real.exp (-((21 / 32 * dsf0 S - 7 / 8 * dsf0 S / 2) * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3 - 2))) *
    (S.toContSeq).c1 (7 / 32) (dsf0 S)

/-- The constant `K₂` of the middle part. -/
def K2dd (S : SeqDom) (N : ℕ) : ℝ := Pdd S N + (S.L : ℝ) ^ 6 * Qdd S N

/-- The rate `κ` of the middle part. -/
def kapdd (S : SeqDom) : ℝ :=
  min (7 / 8 * dsf0 S / 2 / 4) (7 / 8 * dsf0 S / 2 / 2) - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))

/-- The rate of the kernel of `X`. -/
def rhoX (S : SeqDom) : ℝ := (1 - 1 / 2) * (7 / 8 * dsf0 S / 2)

/-- The rate of the kernels of the local `X_□`. -/
def rhoQ (S : SeqDom) : ℝ := (1 - 1 / 2) * (7 / 8 * dsf0 S)

/-- **The common rate** `δ = min{θ_C, ρ_X, κ, ρ_□}`. -/
def deltaW (S : SeqDom) (N : ℕ) : ℝ := min (thetaC S N) (min (rhoX S) (min (kapdd S) (rhoQ S)))

/-- The constant of the kernel of `X` with the summation constant `c_X`. -/
def bXdd (S : SeqDom) (N : ℕ) (cX : ℝ) : ℝ :=
  Real.sqrt N * 2 * (cX * (S.L : ℝ) ^ (2 : ℤ).natAbs *
    (((SequenceAverages.a0 S) ^ 2 * Real.sqrt N * BGdd S N) * ((SequenceAverages.a0 S) ^ 2 * Real.sqrt N * BGdd S N))
    * 2)

/-! Signs of the constants, proved in a small context (inside the instantiated theorem the local hypotheses make
`positivity` expensive). -/

lemma CvS_nonneg (S : SeqDom) (N : ℕ) : 0 ≤ Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4) := by
  have := dsf0_pos S
  unfold Cv SFBounds.C2 CTh CF SFLocal.Ksf Csc Summation.ContSeq.c1
  positivity

lemma BGdd_nonneg (S : SeqDom) (N : ℕ) : 0 ≤ BGdd S N := by
  have := CvS_nonneg S N; unfold BGdd; positivity

lemma Pdd_nonneg (S : SeqDom) (N : ℕ) : 0 ≤ Pdd S N := by
  have := CvS_nonneg S N; have := BGdd_nonneg S N
  unfold Pdd Summation.ContSeq.c1; positivity

lemma Qdd_nonneg (S : SeqDom) (N : ℕ) : 0 ≤ Qdd S N := by
  have := BGdd_nonneg S N
  unfold Qdd Summation.ContSeq.c1; positivity

lemma K2dd_nonneg (S : SeqDom) (N : ℕ) : 0 ≤ K2dd S N := by
  have := Pdd_nonneg S N; have := Qdd_nonneg S N
  unfold K2dd; positivity

lemma bXqC_nonneg (S : SeqDom) (N : ℕ) {cT : ℝ} (hcT : 0 ≤ cT) : 0 ≤ bXqC S N cT := by
  have := SequenceAverages.a0_pos S; have := CvS_nonneg S N
  unfold bXqC; positivity

lemma bXdd_nonneg (S : SeqDom) (N : ℕ) {cX : ℝ} (hcX : 0 ≤ cX) : 0 ≤ bXdd S N cX := by
  have := SequenceAverages.a0_pos S; have := BGdd_nonneg S N
  unfold bXdd; positivity

lemma rhoX_pos (S : SeqDom) : 0 < rhoX S := by
  have := dsf0_pos S; unfold rhoX; positivity

lemma rhoQ_pos (S : SeqDom) : 0 < rhoQ S := by
  have := dsf0_pos S; unfold rhoQ; positivity

lemma rhoG_pos (S : SeqDom) : 0 < 7 / 8 * dsf0 S / 2 := by
  have := dsf0_pos S; positivity

/-- The condition on the multiscale averages, from `L ≥ 3` and `m_T ≥ 2`. -/
lemma nn_ge_of (S : SeqDom) (hL3 : 3 ≤ S.L) (hmT : 2 ≤ S.mT) :
    ∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l := by
  intro l
  have hLe := SequenceAverages.L_eq S
  unfold MultiscaleAverages.nn
  rw [← hLe]
  have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - l)) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

lemma logRM_nonneg (S : SeqDom) : 0 ≤ Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast S.Lpos)) (by positivity)

open scoped Classical in
/-- **The block inverse at the walk configuration.** -/
theorem block_inverse_concrete [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput) (hN : 1 ≤ N)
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
            -- the summations and the parameters of the rates
            ∀ {cX cS cT : ℝ}, 0 ≤ cT →
            4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ 1 / 2 * (7 / 8 * dsf0 S / 2) / 2 →
            (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(1 / 2 * (7 / 8 * dsf0 S / 2) / 2 * dB S y z)) ≤ cX) →
            2 * (Real.log S.L / ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)) ≤ 1 / 2 * (7 / 8 * dsf0 S) / 2 →
            (∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q)
              (y : Bp (cubeT hM hR hq hme heM)), ∑ z : Bp (cubeT hM hR hq hme heM),
                Real.exp (-(1 / 2 * (7 / 8 * dsf0 S) / 2 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) →
            4 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ deltaW S N / 8 →
            4 * (Real.log S.L / ((S.L ^ (e - m') * S.L ^ m' : ℕ) : ℝ)) ≤ deltaW S N / 8 →
            (∀ y : Bp S, ∑ z : Bp S, Real.exp (-(deltaW S N / 8 * dB S y z)) ≤ cS) →
            (∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q)
              (y : Bp (cubeT hM hR hq hme heM)), ∑ z : Bp (cubeT hM hR hq hme heM),
                Real.exp (-(deltaW S N / 8 * dB (cubeT hM hR hq hme heM) y z)) ≤ cT) →
            -- the smallness of `R_C`
            48 * ((cS * (S.L : ℝ) ^ 4 * (bXdd S N cX * (Real.sqrt N * KcC S N)) *
                Real.exp (-(deltaW S N / 8 * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3))) +
              cS * (S.L : ℝ) ^ 4 *
                ((Real.sqrt N * 2 * ((SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 * Real.sqrt N) *
                  (K2dd S N * 2)) * (Real.sqrt N * KcC S N)) +
              cT * (S.L : ℝ) ^ 4 *
                ((bXqC S N cT * ((776 * max C1 3 * S.L + 3) * S.L / (S.L : ℝ) ^ S.mM) * (2 / deltaW S N)) *
                  (Real.sqrt N * KcC S N))) * Real.sqrt N) * cS ≤ 1 / 2 →
            IsUnit (Acorner hG U) ∧
              (∀ μ, XgD S hG U (EB hG (Ring.inverse (Acorner hG U) (EB hG μ))) = EB hG μ) ∧
              ∀ μ y, nrmD S (EB hG (Ring.inverse (Acorner hG U) (EB hG μ))) y ≤
                2 * ((48 : ℕ) * (Real.sqrt N * KcC S N) * Real.sqrt N * aB S y ^ (-4 : ℤ)) *
                  (Real.sqrt N * ∑ y', Real.exp (-(deltaW S N / 8 * dB S y y')) * nrmD S μ y') := by
  obtain ⟨cD, hcD, m0D, hm0D, aD, haD, hDD⟩ := domain_diff_iii_sq G hGc hG hN hconn L hL
  obtain ⟨m0K, hm0K, aK, haK, hKer⟩ := Gp_ker G hGc hG hN hconn L hL
  obtain ⟨m0U, hm0U, aU, haU, hUnit⟩ := Gp_unit G hGc hG hN hconn L hL
  obtain ⟨m0C, hm0C, aC, haC, cC, hcC, KoW, CW', hcube⟩ := cube_inputs G hGc hG hN hconn L hL
  obtain ⟨cW, hcW, hWb⟩ := Wf_bounds_wide ((L - 1) / 2) (by omega) G hGc hN
  obtain ⟨cL, hcL, hWl⟩ := Wlev_bounds_wide ((L - 1) / 2) (by omega) G hGc hN
  refine ⟨min cD (min cW (min cL cC)), lt_min hcD (lt_min hcW (lt_min hcL hcC)),
    max m0D (max m0K (max m0U m0C)), le_trans hm0D (le_max_left _ _),
    min aD (min aK (min aU aC)), lt_min haD (lt_min haK (lt_min haU haC)), KoW, CW', ?_⟩
  intro S hM hR e m' hme heM hSL hM3 hTor he hm hRe hRM U0 α₀ hα0 hreg hU0G hαs A'' hA''c α₁ hα₁ hα14 hαc hA''v
    U hU α α' hα hα' hsum hsa hsmall hr716 hr732 hr764 hεR hrT C1 C2 hC10 hC1 hC20 hC2 hsm hsmT hαcT hWc hWcT
    cX cS cT hcT hεX hsumX hεT0 hsumT0 hεS hεT hsumS hsumT hsmallR
  -- the constants
  have hcD' : (min cD (min cW (min cL cC))) ≤ cD := min_le_left _ _
  have hcW' : (min cD (min cW (min cL cC))) ≤ cW := (min_le_right _ _).trans (min_le_left _ _)
  have hcL' : (min cD (min cW (min cL cC))) ≤ cL := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcC' : (min cD (min cW (min cL cC))) ≤ cC :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hmD : m0D ≤ m' := le_trans (le_max_left _ _) hm
  have hmK : m0K ≤ m' := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hm
  have hmU : m0U ≤ m' := le_trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have hmC : m0C ≤ m' := le_trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))) hm
  have haD' : 18 * (S.L : ℝ) ^ 2 * (α + α') ≤ aD := hsa.trans (min_le_left _ _)
  have haK' : 18 * (S.L : ℝ) ^ 2 * (α + α') ≤ aK := hsa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haU' : 18 * (S.L : ℝ) ^ 2 * (α + α') ≤ aU :=
    hsa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have haC' : 18 * (S.L : ℝ) ^ 2 * (α + α') ≤ aC :=
    hsa.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the setting
  have hL3 : 3 ≤ S.L := hSL ▸ hL
  have hmT : 2 ≤ S.mT := by
    by_contra hc'
    push_neg at hc'
    have : S.L ^ S.mT ≤ S.L ^ S.mM := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hhS : SequenceAverages.hS S = (L - 1) / 2 := by unfold SequenceAverages.hS; rw [hSL]
  have hn := nn_ge_of S hL3 hmT
  have hGG := AverageHolo.carrier_le_complexified G hGc hconn
  have hUe : U = AverageHolo.moveC U0 A'' := funext fun μ => funext fun x => hU μ x
  have hUc : ∀ μ x, U μ x ∈ G.complexified := fun μ x => by
    rw [hU μ x]
    exact G.complexified.mul_mem (Subgroup.subset_closure ⟨A'' μ x, hA''c μ x, rfl⟩) (hGG (hU0G μ x))
  have hδ0 := dsf0_pos S
  -- the transports
  have hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := fun y hy x hx Z => by
    rw [hUe]
    exact hWb S hhS hRM hn hGG U0 α₀ hα0 hreg hU0G (hαs.trans hcW') A'' hA''c α₁ hα₁ hA''v
      (hαc.trans_le hcW') y hy x hx Z
  have hWlS : ∀ (j : ℕ) (y : Site (SequenceAverages.N0 S)) (hlat : Blocks.InLat S.L j y), j ≤ S.k →
      y ∈ (S.toDomSeq).Ω j → ∀ (x : Site (SequenceAverages.N0 S)) (Z : Mat),
        ‖Ad (Wlev S U j y hlat x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wlev S U j y hlat x)⁻¹ Z‖ ≤ 2 * ‖Z‖ :=
    fun j y hlat hjk hyΩ x Z => by
      rw [hUe]
      exact hWl S hhS hRM hn hGG U0 α₀ hα0 hreg hU0G (hαs.trans hcL') A'' hA''c α₁ hα₁ hA''v
        (hαc.trans_le hcL') j y hlat hjk hyΩ x Z
  -- `G'`: its kernel, its invertibility, and `π_𝔤`
  have hGk := hKer S hM hR hme heM hSL hM3 he hmK hRe U α α' hα hα' hsum haK' hsmall hr716 hC10 hC1 hC20 hC2 hsm
  have hΔ := hUnit S hM hR hme heM hSL hM3 he hmU hRe U α α' hα hα' hsum haU' hsmall hr716 hC10 hC1 hC20 hC2 hsm
  have hcomm := DeltaS_comm_pi S hG U (Wf S U) (fun μ x Z => proj_Ad hG (hUc μ x) Z)
    (fun y hy x hx Z => proj_Ad hG (hWc y hy x hx) Z)
  obtain ⟨hπG, hGpS⟩ := pi_facts_univ S hG U hUc hWc hΔ
  have hcX : 0 ≤ cX := by
    obtain ⟨y0, hy0⟩ := (⟨⟨_, bc_mem_detB S 0⟩⟩ : Nonempty (Bp S))
    exact (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsumX ⟨y0, hy0⟩)
  have hε0 := logRM_nonneg S
  have hX := X_kernel S hG U hcomm hΔ hWS (BG := BGdd S N) (BGdd_nonneg S N) (rhoG_pos S).le hcX
    (fun μ y => (hGk μ y).trans (le_of_eq (by ring))) (by linarith only [hεX, hε0]) hsumX
  -- the cubes
  have data := fun (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q) =>
    hcube S hM hR hme heM hq hSL he hmC hRe U α α' hα hα' hsum haC' (hsmall q hq) hsmT (hαcT.trans_le hcC') hUc
      (hWcT q hq) hWlS hcT hεT0 (hsumT0 q hq)
  -- the middle part
  have hsq : ∀ (q : (WalkBridge.toScales S hM hR).Idx) (hq : (WalkBridge.toDomains S hM hR).InD q)
      (g : Site (SequenceAverages.N0 S) → Mat) (y' : Bp S), hW S hM hR q y'.1 ≠ 0 → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y'.1) y'.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ (y : Bp S) {x : Site (SequenceAverages.N0 S)}, x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1 →
        ‖DqL hM hR hq hme heM U g x‖ ≤
          K2dd S N * (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) * Real.exp (-(kapdd S * dB S y y')) * gs := by
    intro q hq
    have hdd := hDD S hM hR hme heM hSL hM3 hTor he hmD hRe hRM U0 α₀ hα0 hreg hU0G (hαs.trans hcD') A'' hA''c α₁
      hα₁ hα14 (hαc.trans_le hcD') hA''v U hU α α' hα hα' hsum haD' hsmall hr716 hr732 hr764 hεR hrT hC10 hC1 hC20
      hC2 hsm q hq
    refine hsq_of_two hM hR hq hme heM U (Pdd_nonneg S N) (Qdd_nonneg S N) (fun g y' hy' gs hgs hsupp hb y x hx => ?_)
    have hd := dist_lt_of_hW_ne hM hR (q := q) hy'
    have hs := sM_pos (S := S) q.1
    refine (hdd g y'.2 (by linarith only [hd, hs]) hgs hsupp hb y hx).trans (le_of_eq ?_)
    have e4 : (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) =
        (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) * (S.L : ℝ) ^ (2 * (S.toDomSeq).sc y.1) := by
      rw [← pow_add]; congr 1; ring
    rw [e4]
    unfold Pdd Qdd dB
    ring
  -- the assembly
  have hθ := thetaC_pos S N
  have hκX : 0 < kapdd S := by
    unfold kapdd
    rw [min_eq_left (by linarith only [hδ0])]
    linarith only [hεX, hε0, hδ0]
  have hδW : 0 < deltaW S N := by
    unfold deltaW
    exact lt_min hθ (lt_min (rhoX_pos S) (lt_min hκX (rhoQ_pos S)))
  have hWθ : deltaW S N ≤ thetaC S N := min_le_left _ _
  have hWX : deltaW S N ≤ rhoX S := (min_le_right _ _).trans (min_le_left _ _)
  have hWk : deltaW S N ≤ kapdd S := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hWQ : deltaW S N ≤ rhoQ S := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hK2 := K2dd_nonneg S N
  have hbXq := bXqC_nonneg S N hcT
  have hbX := bXdd_nonneg S N hcX
  exact block_inverse_parts hM hR hme heM hG U hM3 (fun q hq => (data q hq).1) hδW hWθ hWX hWk hWQ
    (KcC_nonneg S N) hbX hK2 hbXq hC10 hC1 (fun q hq => (data q hq).2.1) hX hπG hGpS hWS
    (fun q hq => (data q hq).2.2.1) (fun q hq => (data q hq).2.2.2.1) hsq (fun q hq => (data q hq).2.2.2.2)
    hεS (fun q hq => hεT) hsumS hsumT hcT hsmallR

end WalkLocal
end CoreLean

end
