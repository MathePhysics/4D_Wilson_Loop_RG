module

public import CoreLean.WilsonLoop.Core.WalkMoveForm
public import CoreLean.PairTerms8
public import CoreLean.SS7a
public import CoreLean.FT1

/-!
# The move from the background quadruple of a gauge field to a pair

Core, `lem:component-weight`, proof of (iv), "The three moves", (3): let `q = (𝐔, 𝐉)`, `𝐔 = e^{ia₀A'}U`, `𝐉 = D^*_UK + D_Uψ + p`, be a pair. The quadruples of the pairs
`q_z = (e^{ia₀zA'}U, J(U) + z(𝐉 - J(U)))`, formed with `zK`, `zψ`, and `p_z = (1 - z)J(U) + zp`, are admissible and holomorphic in `z`; they lead from the quadruple of
`U` with its current at `z = 0` to the quadruple of the pair at `z = 1`.
-/

@[expose] public section

open Finset
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages LatticePaths
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField RetainedVariational

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The third entry of the quadruple of a pair (Core, `lem:argument-admissible`(ii)): `p'' = 𝐉 - D^*_𝐔K - D_𝐔ψ` at the bonds which are interior bonds of `Z`. -/
def pairRemainder (S : SeqDom) (Z : Set (Site (SequenceAverages.N0 S))) (U V : Config N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
    (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) := fun μ x =>
  if IsInteriorBond S Z μ x then
    p μ x + (Ds2 (PairConcrete.aC S) U K μ x - Ds2 (PairConcrete.aC S) V K μ x) + (D0 (PairConcrete.aC S) U ψ μ x - D0 (PairConcrete.aC S) V ψ μ x)
  else 0

/-- **The move to a pair** (Core, `lem:component-weight`, proof, "the three moves", (3)). The constants `c'₅`, `B'₂`, `m₁` are those of `lem:argument-admissible`(ii).
On a union `Y` of cubes of `π_n` let the gauge field `U` be regular in the units `a(x)` with the constant `t` on `Y^∼`, and let the form `A'` and the forms `K`, `ψ`,
`p` of the second entry satisfy the bounds with `n'` and `γ₀`. If `t + n' + γ₀ < c = min(c'_Γ, γ)/(64L³)`, the quadruple of the pair is admissible on `Y`, and it is
reached from the quadruple of `U` with its current by a move of the cost `2(t + n' + γ₀)/c`. -/
theorem exists_walkMove_pair (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Mat)ˣ))
    (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) :
    ∃ (c5' B2' : ℝ) (m₁ : ℕ), 0 < c5' ∧ 0 ≤ B2' ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → S.Ω (n + 2) = ∅ → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (mw RW : ℕ) (hmw : mw ≤ (oldSeq S n).mM), (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM → 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw →
    ∀ (hC : RetainedBaseCells (oldSeq S n) mw) (hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
      (hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
    ∀ (ccube cE cGam cGam' γ β βd : ℝ) (RX : ℕ), 0 < cGam' → cGam' ≤ cGam → cGam ≤ cE → cE ≤ ccube → ccube ≤ 1 / 48 → 0 < γ → 0 < β → β ≤ βd → βd < 1 →
    ∀ (Y : Set (Tor (ellT S.L S.mT))), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
    ∀ (W : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mw RW ΩD W →
    let Yt := tilde S (gridSide S (S.L ^ S.mM) n) Y ∩ latSupport S W
    ∀ (U : Config N (SequenceAverages.N0 S)) (A' : Form1 N (SequenceAverages.N0 S)) (K : Form2 N (SequenceAverages.N0 S))
      (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) (t n' γ₀ : ℝ), 0 ≤ t → 0 ≤ n' → 0 ≤ γ₀ → 0 < t + n' + γ₀ →
      (∀ μ x, U μ x ∈ G.carrier) → (∀ μ x, A' μ x ∈ G.lieC) → (∀ μ ν x, K μ ν x ∈ G.lieC) → (∀ x, ψ x ∈ G.lieC) → (∀ μ x, p μ x ∈ G.lieC) →
      (∀ μ ν x, K ν μ x = -K μ ν x) →
      (∀ μ ν x, μ ≠ ν → PlaqIn (RetainedSmallField.fineSet S Yt) μ ν x → hs ((plaq U μ ν x : Mat) - 1) ≤ t * (a0 S / vectorBlockSpacing S x) ^ 2) →
      (∀ μ x, IsInteriorBond S (RetainedSmallField.fineSet S Yt) μ x → vectorBlockSpacing S x ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖ ≤ t) →
      (∀ x ∈ RetainedSmallField.fineSet S (Y ∩ latSupport S W), vectorBlockSpacing S x * ‖fun μ => A' μ x‖ +
        vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖ ≤ n') →
      LocalSizeAt Yt U βd γ₀ K ψ p →
      ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t ≤ c5' →
      2 * (S.L : ℝ) ^ 2 * B2' * ((2 * RW + 20) * S.L * (S.L : ℝ) ^ mw + 2 * (S.L : ℝ) ^ m₁) * t ≤ cGam' / 2 →
    ∀ c : ℝ, c = min cGam' γ / (64 * (S.L : ℝ) ^ 3) → t + n' + γ₀ < c →
    ∀ X ⊆ RetainedSmallField.fineSet S Y, (∀ μ x, x ∈ X → x + unit _ μ ∈ X → IsInteriorBond S (RetainedSmallField.fineSet S (Y ∩ latSupport S W)) μ x) →
      Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X (⟨AverageHolo.moveC U (PairConcrete.aC S • A'), K, ψ,
        pairRemainder S (RetainedSmallField.fineSet S (Y ∩ latSupport S W)) U (AverageHolo.moveC U (PairConcrete.aC S • A')) K ψ p⟩ : Quad (walkSeq S n mw hmw hC) N) ∧
      WalkMove (S := walkSeq S n mw hmw hC) hD RW hG (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X
        ⟨U, 0, 0, current (PairConcrete.aC S) hG U⟩
        ⟨AverageHolo.moveC U (PairConcrete.aC S • A'), K, ψ,
          pairRemainder S (RetainedSmallField.fineSet S (Y ∩ latSupport S W)) U (AverageHolo.moveC U (PairConcrete.aC S • A')) K ψ p⟩ (2 / (c / (t + n' + γ₀))) := by
  obtain ⟨c5', B2', m₁, hc5, hB2, hAA⟩ := argument_admissible_ii_T G hG hGc hconn R₀ hR₀
  refine ⟨c5', B2', m₁, hc5, hB2, ?_⟩
  intro S n hSL hn hΩ hmT mw RW hmw hsz h126 hC hM hR ΩD hD _ ccube cE cGam cGam' γ β βd RX hc0 hc1 hc2 hc3 hc48 hγ hβ hββ hβ1 Y hY W hWs Yt U A' K ψ p t n' γ₀ ht hn0 hγ₀ hρ
    hU hA hK hψ hp hKa hP hJ hAb hsize n1 n2 c hc hρc X hXY hXi
  have hcx : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G hGc hconn
  set ρ := t + n' + γ₀ with hρdef
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := zero_lt_one.trans_le hL1
  have hL3 : (1 : ℝ) ≤ (S.L : ℝ) ^ 3 := one_le_pow₀ hL1
  have hL23 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have hc64 : 64 * (S.L : ℝ) ^ 3 * c = min cGam' γ := by rw [hc]; field_simp
  have hc1' : 64 * ((S.L : ℝ) ^ 3 * c) ≤ cGam' := by rw [← mul_assoc, hc64]; exact min_le_left _ _
  have hc2' : 64 * ((S.L : ℝ) ^ 3 * c) ≤ γ := by rw [← mul_assoc, hc64]; exact min_le_right _ _
  have hT : 1 < c / ρ := (one_lt_div hρ).2 hρc
  have hUc : ∀ (z : ℂ) μ x, AverageHolo.moveC U (PairConcrete.aC S • (z • A')) μ x ∈ G.complexified := fun z μ x => by
    rw [← expMul_eq_moveC]
    exact expMul_mem _ hG (fun i y => hcx (hU i y)) (fun i y => (GaugeGroup.lieCSubmodule hG).smul_mem z (hA i y)) μ x
  -- the third entry along the move
  let pz : ℂ → Form1 N (SequenceAverages.N0 S) := fun z => (1 - z) • current (PairConcrete.aC S) hG U + z • p
  let P : ℂ → Form1 N (SequenceAverages.N0 S) := fun z =>
    pairRemainder S (RetainedSmallField.fineSet S (Y ∩ latSupport S W)) U (AverageHolo.moveC U (PairConcrete.aC S • (z • A'))) (z • K) (z • ψ) (pz z)
  have hzK : ∀ (z : ℂ) μ ν x, (z • K) μ ν x ∈ G.lieC := fun z μ ν x => (GaugeGroup.lieCSubmodule hG).smul_mem z (hK μ ν x)
  have hzψ : ∀ (z : ℂ) x, (z • ψ) x ∈ G.lieC := fun z x => (GaugeGroup.lieCSubmodule hG).smul_mem z (hψ x)
  have hpz : ∀ z μ x, pz z μ x ∈ G.lieC := fun z μ x => (GaugeGroup.lieCSubmodule hG).add_mem
    ((GaugeGroup.lieCSubmodule hG).smul_mem _ (current_mem _ hG (fun i y => hcx (hU i y)) μ x)) ((GaugeGroup.lieCSubmodule hG).smul_mem z (hp μ x))
  have hPm : ∀ z μ x, P z μ x ∈ G.lieC := fun z μ x => by
    simp only [P, pairRemainder]
    split_ifs
    · refine (GaugeGroup.lieCSubmodule hG).add_mem ((GaugeGroup.lieCSubmodule hG).add_mem (hpz z μ x) ((GaugeGroup.lieCSubmodule hG).sub_mem ?_ ?_))
        ((GaugeGroup.lieCSubmodule hG).sub_mem ?_ ?_)
      · exact PairTerms.Ds2_mem_at hG _ (fun i y => hcx (hU i y)) fun ν _ => ⟨hzK z ν μ x, hzK z ν μ _⟩
      · exact PairTerms.Ds2_mem_at hG _ (hUc z) fun ν _ => ⟨hzK z ν μ x, hzK z ν μ _⟩
      · exact PairTerms.D0_mem_at hG _ (fun i y => hcx (hU i y)) (hzψ z x) (hzψ z _)
      · exact PairTerms.D0_mem_at hG _ (hUc z) (hzψ z x) (hzψ z _)
    · exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have h1 : ∀ z : ℂ, AnalyticAt ℂ (fun z : ℂ => z • A') z := fun z => analyticAt_id.smul analyticAt_const
  have h1K : ∀ z : ℂ, AnalyticAt ℂ (fun z : ℂ => z • K) z := fun z => analyticAt_id.smul analyticAt_const
  have h1ψ : ∀ z : ℂ, AnalyticAt ℂ (fun z : ℂ => z • ψ) z := fun z => analyticAt_id.smul analyticAt_const
  have hPa : ∀ z, AnalyticAt ℂ P z := fun z => by
    have hV : ∀ μ x, AnalyticAt ℂ (fun z : ℂ => (AverageHolo.moveC U (PairConcrete.aC S • (z • A')) μ x : Mat)) z := fun μ x =>
      (RelativeAverage.moveC_analyticAt U (PairConcrete.aC S • (z • A')) μ x).comp_of_eq ((h1 z).fun_const_smul (c := PairConcrete.aC S)) rfl
    have hKz : ∀ μ ν x, AnalyticAt ℂ (fun z : ℂ => (z • K) μ ν x) z := fun μ ν x => analyticAt_id.smul analyticAt_const
    have hψz : ∀ x, AnalyticAt ℂ (fun z : ℂ => (z • ψ) x) z := fun x => analyticAt_id.smul analyticAt_const
    refine analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => ?_
    by_cases hi : IsInteriorBond S (RetainedSmallField.fineSet S (Y ∩ latSupport S W)) μ x
    · have h2 : AnalyticAt ℂ (fun z : ℂ => (1 - z) • current (PairConcrete.aC S) hG U μ x + z • p μ x) z :=
        ((analyticAt_const.fun_sub analyticAt_id).smul analyticAt_const).fun_add (analyticAt_id.smul analyticAt_const)
      have h3 := (RetainedSmallField.Ds2_family_analyticAt (PairConcrete.aC S) (fun _ : ℂ => U) (fun z => z • K) (fun _ _ => analyticAt_const) hKz μ x).fun_sub
        (RetainedSmallField.Ds2_family_analyticAt (PairConcrete.aC S) (fun z : ℂ => AverageHolo.moveC U (PairConcrete.aC S • (z • A'))) (fun z => z • K) hV hKz μ x)
      have h4 := (RetainedSmallField.Dfw_family_analyticAt (PairConcrete.aC S) (fun _ : ℂ => U) (fun z => z • ψ) (fun _ _ => analyticAt_const) hψz μ x).fun_sub
        (RetainedSmallField.Dfw_family_analyticAt (PairConcrete.aC S) (fun z : ℂ => AverageHolo.moveC U (PairConcrete.aC S • (z • A'))) (fun z => z • ψ) hV hψz μ x)
      exact ((h2.fun_add h3).fun_add h4).congr (Filter.Eventually.of_forall fun s => (ite_eq_left hi).symm)
    · exact (analyticAt_const (v := (0 : Mat))).congr (Filter.Eventually.of_forall fun s => (ite_eq_right hi).symm)
  -- the bounds along the move
  have hadm : ∀ z : ℂ, ‖z‖ < c / ρ → Admissible hD RW (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β) X
      (⟨AverageHolo.moveC U (PairConcrete.aC S • (z • A')), z • K, z • ψ, P z⟩ : Quad (walkSeq S n mw hmw hC) N) := by
    intro z hz
    have hzρ : ‖z‖ * ρ < c := by rwa [lt_div_iff₀ hρ] at hz
    have hz0 := norm_nonneg z
    have e0 : ‖z‖ * ρ = ‖z‖ * t + ‖z‖ * n' + ‖z‖ * γ₀ := by rw [hρdef]; ring
    have e1 : 0 ≤ ‖z‖ * t := by positivity
    have e2 : 0 ≤ ‖z‖ * n' := by positivity
    have e3 : 0 ≤ ‖z‖ * γ₀ := by positivity
    have e4 : ‖1 - z‖ * t ≤ t + ‖z‖ * t := by
      have := mul_le_mul_of_nonneg_right (norm_sub_le (1 : ℂ) z) ht
      rwa [norm_one, add_mul, one_mul] at this
    set g := ‖z‖ * γ₀ + ‖1 - z‖ * t with hg
    have hg0 : 0 ≤ g := by positivity
    have hgc : g < 2 * c := by linarith only [hg, e4, e0, hzρ, e2, hρc, hρdef, hn0, hγ₀]
    have hzg : ‖z‖ * γ₀ ≤ g := by have : 0 ≤ ‖1 - z‖ * t := by positivity
                                  linarith only [this, hg]
    have hcL : 0 ≤ (S.L : ℝ) ^ 3 * c := mul_nonneg (by positivity) (hρ.trans hρc).le
    have hsz' : LocalSizeAt Yt U βd g (z • K) (z • ψ) (pz z) := by
      intro x hx
      have hv := vectorBlockSpacing_pos S x
      have hsm : ∀ {y y' q : ℝ}, 0 ≤ q → y' ≤ ‖z‖ * y → q * y ≤ γ₀ → q * y' ≤ g := fun {y y' q} hq h1 h2 => by
        calc q * y' ≤ q * (‖z‖ * y) := mul_le_mul_of_nonneg_left h1 hq
          _ = ‖z‖ * (q * y) := by ring
          _ ≤ ‖z‖ * γ₀ := mul_le_mul_of_nonneg_left h2 hz0
          _ ≤ g := hzg
      obtain ⟨s1, s2, s3, s4, s5⟩ := hsize x hx
      refine ⟨fun μ ν hμν hx' => hsm (by positivity) (norm_smul_le z _) (s1 μ ν hμν hx'),
        hsm (by positivity) (RetainedSmallField.holderNormOn_smul_le z) s2, hsm (by positivity) (norm_smul_le z _) s3,
        hsm (by positivity) (RetainedSmallField.holderNormOn_smul_le z) s4, fun μ hi => ?_⟩
      have h2 : ‖pz z μ x‖ ≤ ‖1 - z‖ * ‖current (PairConcrete.aC S) hG U μ x‖ + ‖z‖ * ‖p μ x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_smul_le (1 - z) (current (PairConcrete.aC S) hG U μ x)) (norm_smul_le z (p μ x)))
      calc vectorBlockSpacing S x ^ 3 * ‖pz z μ x‖
          ≤ vectorBlockSpacing S x ^ 3 * (‖1 - z‖ * ‖current (PairConcrete.aC S) hG U μ x‖ + ‖z‖ * ‖p μ x‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ‖1 - z‖ * (vectorBlockSpacing S x ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖) + ‖z‖ * (vectorBlockSpacing S x ^ 3 * ‖p μ x‖) := by ring
        _ ≤ ‖1 - z‖ * t + ‖z‖ * γ₀ :=
          add_le_add (mul_le_mul_of_nonneg_left (hJ μ x hi) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (s5 μ hi) hz0)
        _ = g := add_comm _ _
    have hAz : ∀ x ∈ RetainedSmallField.fineSet S (Y ∩ latSupport S W), vectorBlockSpacing S x * ‖fun μ => (z • A') μ x‖ +
        vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U (z • A') q x‖ ≤ ‖z‖ * n' := fun x hx => by
      have hv := vectorBlockSpacing_pos S x
      have h2 : ‖fun μ => (z • A') μ x‖ ≤ ‖z‖ * ‖fun μ => A' μ x‖ := norm_smul_le z fun μ => A' μ x
      have h3 : ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U (z • A') q x‖ ≤
          ‖z‖ * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖ := by
        rw [show (fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U (z • A') q x) =
          z • fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x from funext fun q => RetainedSmallField.gradU_smul _ U A' z q x]
        exact norm_smul_le z _
      calc _ ≤ vectorBlockSpacing S x * (‖z‖ * ‖fun μ => A' μ x‖) +
            vectorBlockSpacing S x ^ 2 * (‖z‖ * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖) :=
            add_le_add (mul_le_mul_of_nonneg_left h2 hv.le) (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ = ‖z‖ * (vectorBlockSpacing S x * ‖fun μ => A' μ x‖ +
            vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hAb x hx) hz0
    have hn2 : (S.L : ℝ) ^ 2 * (‖z‖ * n') ≤ (S.L : ℝ) ^ 3 * c := mul_le_mul hL23 (by linarith only [e0, hzρ, e1, e3]) e2 (by positivity)
    have hg2 : (S.L : ℝ) ^ 3 * g ≤ 2 * ((S.L : ℝ) ^ 3 * c) :=
      (mul_le_mul_of_nonneg_left hgc.le (by positivity)).trans_eq (by ring)
    exact (hAA S n hSL hn.le hΩ hmT mw RW hmw hsz h126 hC hM hR hD ccube cE cGam cGam' γ β βd RX hc0 hc1 hc2 hc3 hc48 hγ hβ hββ hβ1 Y hY W hWs
      U (z • A') (z • K) (z • ψ) (pz z) t (‖z‖ * n') g hU (fun i y => (GaugeGroup.lieCSubmodule hG).smul_mem z (hA i y))
      (fun μ ν x => (congrArg (z • ·) (hKa μ ν x)).trans (smul_neg z _)) hP hJ (WalkFamilies.FormBoundOn.of_norm hAz)
      (WalkFamilies.LocalSizeAt.mono (Set.inter_subset_inter_left _ Set.subset_union_left) (hβ.le.trans hββ) hsz') n1 (by linarith only [n2, hn2, hc1', hcL, hc0])
      (by linarith only [hg2, hc2', hcL, hγ])).1.mono hXY
  have h0 : AverageHolo.moveC U (PairConcrete.aC S • ((0 : ℂ) • A')) = U := by rw [zero_smul, smul_zero, AverageHolo.moveC_zero]
  have e1 : (⟨AverageHolo.moveC U (PairConcrete.aC S • ((1 : ℂ) • A')), (1 : ℂ) • K, (1 : ℂ) • ψ, P 1⟩ : Quad (walkSeq S n mw hmw hC) N) =
      ⟨AverageHolo.moveC U (PairConcrete.aC S • A'), K, ψ,
        pairRemainder S (RetainedSmallField.fineSet S (Y ∩ latSupport S W)) U (AverageHolo.moveC U (PairConcrete.aC S • A')) K ψ p⟩ := by
    simp only [P, pz, one_smul, sub_self, zero_smul, zero_add]
  have e2 : (⟨AverageHolo.moveC U (PairConcrete.aC S • A'), K, ψ,
      pairRemainder S (RetainedSmallField.fineSet S (Y ∩ latSupport S W)) U (AverageHolo.moveC U (PairConcrete.aC S • A')) K ψ p⟩ : Quad (walkSeq S n mw hmw hC) N).EqOn
      ⟨AverageHolo.moveC U (PairConcrete.aC S • ((1 : ℂ) • A')), (1 : ℂ) • K, (1 : ℂ) • ψ, P 1⟩ X := by
    rw [e1]; exact ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
  refine ⟨?_, walkMove_of_curve hG (T := walkSeq S n mw hmw hC) U (fun z => z • A') (fun z => z • K) (fun z => z • ψ) P hT
    (fun z μ x => (GaugeGroup.lieCSubmodule hG).smul_mem z (hA μ x)) hzK hzψ hPm h1 h1K h1ψ hPa hadm ⟨fun x _ => ?_, fun μ x hx hx' => ⟨?_, ?_⟩, fun μ ν x _ _ _ _ => ?_⟩
    e2⟩
  · have h2 := hadm 1 (by rwa [norm_one])
    rwa [e1] at h2
  · exact (zero_smul ℂ (ψ x)).symm
  · exact (congrFun (congrFun h0 μ) x).symm
  · have hz : ∀ (V : Config N (SequenceAverages.N0 S)), Ds2 (PairConcrete.aC S) V ((0 : ℂ) • K) μ x = 0 := fun V => by rw [Ds2_smul, zero_smul]; rfl
    refine ((ite_eq_left (hXi μ x hx hx')).trans ?_).symm
    rw [hz, hz, h0, sub_self, sub_self, add_zero, add_zero]
    change (1 - (0 : ℂ)) • current (PairConcrete.aC S) hG U μ x + (0 : ℂ) • p μ x = _
    rw [sub_zero, one_smul, zero_smul, add_zero]
    rfl
  · exact (zero_smul ℂ (K μ ν x)).symm

end CoreLean.WalkFamilies

end
