module

public import CoreLean.SBW63
public import CoreLean.PartitionTorus

@[expose] public section

/-! # `lem:scalar-block-inverse-walks`: the inputs of one cube and the conditions on `M_w`, uniformly

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks` (l. 9929–9946). `cube_facts_uniform` collects, with one
smallness number `c` and one threshold `m₀`, the cube inputs (`cube_inputs_adm`) and the block bounds of the five terms
of one cube (`IQ_HB_adm`, `Z1_HB_adm`, `Z2_HB_adm`, `Ecomm_HB_adm`, with the Lipschitz constant of the profile,
`prof_lip`) in the form `sbi_per_seq` uses. `seq_thresholds` turns lower bounds on `M_w = L^{m_M}` into the conditions
`27M ≥ r₁`, `27δM ≥ 16 log L` of `lem:walk-expansion-product` and `c₁N''θ_C ≤ ½` (`theta_seq_le`, `half_of_le`).
* `walkConfig_mono`, `admissible_Qw_mono`, `cube_facts_uniform`, `seq_thresholds`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SmallFieldBlocks
  SmallFieldDecay SFBounds CompressedInverse WalkIdentities
open scoped Classical

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- `WalkConfig` is monotone in the smallness number. -/
lemma walkConfig_mono {G : GaugeGroup N} {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))} {a a' : ℝ} (h : a ≤ a')
    {U : Config N (SequenceAverages.N0 S)} (hU : WalkConfig G S ΩD a U) : WalkConfig G S ΩD a' U := by
  obtain ⟨U₀, α₀, A, α₁, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hU
  exact ⟨U₀, α₀, A, α₁, h1, h2, h3, h4, h5, h6, h7, h8.trans h⟩

omit [NeZero N] in
/-- Admissibility for `𝔔_w = Qw c` is monotone in `c`. -/
lemma admissible_Qw_mono {G : GaugeGroup N} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))} {RW : ℕ} {c c' : ℝ} (h : c ≤ c')
    {Y : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N}
    (hΦ : Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G c) Y Φ) :
    Admissible hD RW (Qw (hM := hM) (hR := hR) (N := N) G c') Y Φ :=
  fun q r hq hr hY => Qw_mono G h q r (hΦ q r hq hr hY)

/-- **The inputs of one cube with one smallness number**: the cube inputs and the block bounds of `𝓘_□`, `𝒬_□`, `𝒵_□`,
`𝒵'_□`, `ℰ_□` at the configurations small on `□̃⁹` with `α + α₁ ≤ c`. -/
theorem cube_facts_uniform (G : GaugeGroup N) (hGc : IsClosed G.mats) (hG : G.LieInput)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (h₀ : ℕ) (hh₀ : 1 ≤ h₀) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∃ c C₁ : ℝ, 0 < c ∧ 0 ≤ C₁ ∧ ∀ S : SeqDom, hS S = h₀ → 3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
        2 ≤ e → m₀ ≤ m' → 21 * S.L ≤ S.L ^ (e - m') →
        (S.toContSeq).r1 1 (dirichletBlockRate S N) ≤ ((S.L ^ e : ℕ) : ℝ) →
      ∀ (hD : GridDirichlet S hM hR (Set.univ : Set (Tor (ellT S.L S.mT)))),
      (∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
        (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ → CubeIn hme heM hD hG hq U) ∧
      (∀ (q : Cube S hM hR) (_ : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
        (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
        HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U
          (hCDir S hM hR hD q * blockDirichletLocalInv hM hR hme heM hD hG U q * hCDir S hM hR hD q *
            blockSiteCorner hG S (S.ef ⁻¹' (Set.univ : Set (Tor (ellT S.L S.mT)))) :
              Module.End ℂ (Site (SequenceAverages.N0 S) → Mat))
          (enl q 4) (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)) (-4) (thetaC S N)) ∧
      (∀ (q : Cube S hM hR) (_ : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
        (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
        HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U (Q1op hG hM hR hme heM hD q U)
          (enl q 4) (2 * (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))) (-4)
          (thetaC S N)) ∧
      (∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
        (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
        HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U
          (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
            Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Q1op hG hM hR hme heM hD q U :
              Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (enl q 6)
          (zConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) (thetaC S N)) (-4) (thetaC S N / 2 / 2)) ∧
      (∀ (q : Cube S hM hR) (hq : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
        (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
        HasBlockBound (pointDataKind (N := N) (S := S)) sourceKind U
          (Zop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
            Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U *
              Gqaop hM hR hme heM (inD_of_inDdir S hM hR hD hq) U * Q1op hG hM hR hme heM hD q U :
              Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (enl q 6)
          (z2Const S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) ((S.toContSeq).c1 1 (dirichletBlockRate S N))
            (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) (thetaC S N)) (-2) (thetaC S N / 2 / 2)) ∧
      (∀ (q : Cube S hM hR) (_ : (toDomainsDirichlet S hM hR hD).InD q) (U : Config N (SequenceAverages.N0 S))
        (α α₁ : ℝ), 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ c → smallCfg G q.1 (enl q 9) U α α₁ →
        HasBlockBound (pointDataKind (N := N) (S := S)) pointDataKind U (Ecomm hG hM hR hme heM hD q U)
          (enl q 4) (ecommConst S N C₁) 0 (thetaC S N / 2)) := by
  obtain ⟨m₀c, hm₀c, cc, hcc, hcube⟩ := cube_inputs_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m₀I, -, cI, hcI, hIQ⟩ := IQ_HB_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m₀1, -, c₁, hc₁, hZ1S⟩ := Z1_HB_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m₀2, -, c₂, hc₂, hZ2S⟩ := Z2_HB_adm G hGc hG hconn h₀ hh₀
  obtain ⟨m₀E, -, cE, hcE, hES⟩ := Ecomm_HB_adm G hGc hG hconn h₀ hh₀
  obtain ⟨C₁, hC₁0, hC₁⟩ := PartitionUnity.prof_lip
  refine ⟨max m₀c (max m₀I (max m₀1 (max m₀2 m₀E))), le_trans hm₀c (le_max_left _ _),
    min cc (min cI (min c₁ (min c₂ cE))), C₁, lt_min hcc (lt_min hcI (lt_min hc₁ (lt_min hc₂ hcE))), hC₁0, ?_⟩
  intro S hhS hmM3 hRM hnn hM hR e m' hme heM he hm h21 hr1e hD
  have hm2 : 2 ≤ m' := le_trans hm₀c (le_trans (le_max_left _ _) hm)
  have hcc' : min cc (min cI (min c₁ (min c₂ cE))) ≤ cc := min_le_left _ _
  have hcI' : min cc (min cI (min c₁ (min c₂ cE))) ≤ cI := (min_le_right _ _).trans (min_le_left _ _)
  have hc₁' : min cc (min cI (min c₁ (min c₂ cE))) ≤ c₁ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc₂' : min cc (min cI (min c₁ (min c₂ cE))) ≤ c₂ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hcE' : min cc (min cI (min c₁ (min c₂ cE))) ≤ cE :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hmI : m₀I ≤ m' := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm1 : m₀1 ≤ m' := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hm
  have hm2' : m₀2 ≤ m' := le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hm
  have hmE : m₀E ≤ m' := le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)) hm
  refine ⟨fun q hq U α α₁ h1 h2 h3 h4 =>
      hcube S hhS hnn hM hR hme heM he (le_trans (le_max_left _ _) hm) h21 hD hq U h1 h2 (h3.trans hcc') h4,
    fun q hq U α α₁ h1 h2 h3 h4 =>
      (hIQ S hhS hRM hnn hM hR hme heM he hmI h21 hD hq (cubeT_RM hme heM hD hq he)
        (cubeT_nT hme heM hD hq hm2) U h1 h2 (h3.trans hcI') h4).1,
    fun q hq U α α₁ h1 h2 h3 h4 =>
      (hIQ S hhS hRM hnn hM hR hme heM he hmI h21 hD hq (cubeT_RM hme heM hD hq he)
        (cubeT_nT hme heM hD hq hm2) U h1 h2 (h3.trans hcI') h4).2,
    fun q hq U α α₁ h1 h2 h3 h4 =>
      hZ1S S hhS hmM3 hRM hnn hM hR hme heM he hm1 h21 hr1e hD hq (cubeT_RM hme heM hD hq he)
        (cubeT_nT hme heM hD hq hm2) U h1 h2 (h3.trans hc₁') h4,
    fun q hq U α α₁ h1 h2 h3 h4 =>
      hZ2S S hhS hmM3 hRM hnn hM hR hme heM he hm2' h21 hr1e hD hq (cubeT_RM hme heM hD hq he)
        (cubeT_nT hme heM hD hq hm2) U h1 h2 (h3.trans hc₂') h4,
    fun q hq U α α₁ h1 h2 h3 h4 =>
      hES S hhS hRM hnn hM hR hme heM he hmE h21 hr1e hD hq (cubeT_RM hme heM hD hq he)
        (cubeT_nT hme heM hD hq hm2) hC₁0 hC₁ U h1 h2 (h3.trans hcE') h4⟩

/-- **The conditions on `M` of `sbi_per_seq`** from lower bounds on `M_w = L^{m_M}`. -/
theorem seq_thresholds (S : SeqDom) (RW : ℕ) {δ BA BG C₁ : ℝ} (hδ : 0 < δ) (hBA : 0 ≤ BA) (hBG : 0 ≤ BG)
    (hC₁ : 0 ≤ C₁) (hR1 : 1 ≤ S.R)
    (h1 : (S.toContSeq).r1 (1 / 4) δ ≤ (S.L : ℝ) ^ S.mM)
    (h2 : (S.toContSeq).r1 (1 / 2) (δ / 4 / 2) ≤ (S.L : ℝ) ^ S.mM)
    (h3 : (S.toContSeq).r1 (1 / 4) (δ / 4 / 2) ≤ (S.L : ℝ) ^ S.mM)
    (h4 : 4 * 4 * Real.log S.L / δ ≤ (S.L : ℝ) ^ S.mM)
    (h5 : 2 * ((S.toContSeq).c1 (1 / 2) (δ / 4 / 2) * countN2 S.L RW) * Ktheta S N RW δ BA BG C₁ ≤
      (S.L : ℝ) ^ S.mM)
    (h6 : 2 * ((S.toContSeq).c1 (1 / 4) (δ / 4 / 2) * countN2 S.L RW) * Ktheta S N RW δ BA BG C₁ ≤
      (S.L : ℝ) ^ S.mM) :
    (S.toContSeq).r1 (1 / 4) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
    4 * 4 * Real.log S.L ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
    (S.toContSeq).r1 (1 / 2) (δ / 4 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
    (S.toContSeq).r1 (1 / 4) (δ / 4 / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) ∧
    (S.toContSeq).c1 (1 / 2) (δ / 4 / 2) * countN2 S.L RW *
      (Real.exp (-(δ * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) *
          (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 *
            (BA * BG * (2 * (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))))) +
        ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 *
          (BA * BG * zConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) (thetaC S N)) +
        (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW *
          (BA * z2Const S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) ((S.toContSeq).c1 1 (dirichletBlockRate S N))
            (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) (thetaC S N)) +
        ecommConst S N C₁) ≤ 1 / 2 ∧
    (S.toContSeq).c1 (1 / 4) (δ / 4 / 2) * countN2 S.L RW *
      (Real.exp (-(δ * ((S.L : ℝ) ^ S.mM / (S.L : ℝ) ^ 3) / 4)) *
          (((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 *
            (BA * BG * (2 * (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))))) +
        ((S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW) ^ 2 *
          (BA * BG * zConst S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) (thetaC S N)) +
        (S.toContSeq).c1 (1 / 4) δ * (S.L : ℝ) ^ (4 : ℝ) * countN2 S.L RW *
          (BA * z2Const S (Real.sqrt N * Cv S (dsf0 S) (Csc S N) (4 * N * (S.L : ℝ) ^ 4))
            (Real.sqrt N * (Real.sqrt N * (Real.sqrt N * KcC S N * SequenceAverages.a0 S ^ 4)))
            ((S.toContSeq).c1 (1 / 2) (thetaC S N)) ((S.toContSeq).c1 1 (dirichletBlockRate S N))
            (Real.sqrt N * max 0 (scalarValueCoeff S N (dsf0 S))) (thetaC S N)) +
        ecommConst S N C₁) ≤ 1 / 2 := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hX : (0 : ℝ) < (S.L : ℝ) ^ S.mM := by positivity
  have hRM : (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have hR1' : (1 : ℝ) ≤ S.R := by exact_mod_cast hR1
    push_cast
    exact le_mul_of_one_le_left hX.le hR1'
  have hN2 : (0 : ℝ) ≤ countN2 S.L RW := by unfold countN2; positivity
  have hθ := theta_seq_le S N RW hδ hBA hBG hC₁
  refine ⟨h1.trans hRM, ?_, h2.trans hRM, h3.trans hRM, half_of_le (mul_nonneg (c1_nonneg (S := S) _ _) hN2) hX h5 hθ,
    half_of_le (mul_nonneg (c1_nonneg (S := S) _ _) hN2) hX h6 hθ⟩
  rw [div_le_iff₀ hδ] at h4
  calc 4 * 4 * Real.log S.L ≤ (S.L : ℝ) ^ S.mM * δ := h4
    _ = δ * (S.L : ℝ) ^ S.mM := mul_comm _ _
    _ ≤ δ * ((S.R * S.L ^ S.mM : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hRM hδ.le

end WalkFamilies
end CoreLean

end
