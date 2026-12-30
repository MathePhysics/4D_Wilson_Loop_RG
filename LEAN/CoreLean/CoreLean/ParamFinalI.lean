module

public import CoreLean.ParamFinalH
public import CoreLean.ParamMonoG

@[expose] public section

/-!
# `prop:parameter-field`: the constants `c₁₂` and `C₁₉`

`parameter_field_uniform`: for `L ≥ 28`, `β ≥ 0`, and the rate `δ` of the families, there is a bound `c⋆` for `c_cube`;
and for every `R_W` and every constant `B` of the families there are `c₁₂ > 0`, `C₁₉`, and radii `a₃(κ₁)`, `a₅(κ₁)` of the
canonical functions, such that at every sequence with `L` blocks and every setting (the conditions of
`def:block-size` on `M`, `R`, `m_M`, the geometry of `cor:propagators`), every `c_cube ≤ c⋆`, every three families of
walk terms on `𝔔_X` with the constants `(B, -1, δ)`, `(B, -1, δ)`, `(B, 1, δ)` and the structure of
`prop:parameter-field`(i), every `κ₁ ≥ 0` with `2^{14}κ₁ ≤ δL^m`, and every `γ ≤ c₁₂e^{-112κ₁}`, the conclusions (ii)–(viii)
hold with `δ₅ = δ/8`, and for families which read their data near the last cubes of their walks the localisation of
`eq:parameter-localisation` holds (`PFLocalisation`, `pf_localisation`), and the field of `σ₀` at the parameters
supported in `σ` is that of `σ` (`PFMono`, `pf_mono`, F597), and the function with a source on separated cubes (`PFSplitSrc`).

The constants: `θ = δ/4`; the constants `c_pair`, `c_avg`, `c₆`, `c_Tr`, `C_Tr` of `prop:triple-set` (`retained_triple_set`),
those of the rows and the levels of the averages (`pfRowConsts_exists`, `pfLevelConsts_exists`), and the constant of
`eq:average-kernels` (`Qat_small_le`) determine `c⋆`; `B_s(κ₁) = max{1, K₀e^{16κ₁}}` with `K₀` the constant of (T1), (T3)
at `κ₁ = 0` and `c_cube = c⋆`; `B' = c_B B_s ≤ ke^{16κ₁}`, `k = c_B max{1, K₀}`; `c₁₂ = D₀k^{-7}` with `D₀` of `pf_D₀`; and
`C₁₉` the sum of the four constants of `pf_conclusions` and of `k` (the bound `B' ≤ ke^{16κ₁}` of (ix)).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

variable {N : ℕ} [NeZero N]

/-- **`prop:parameter-field`, the constants uniform in the sequence.** -/
theorem parameter_field_uniform {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL : 28 ≤ L) (β δ : ℝ)
    (hβ : 0 ≤ β) (hδ : 0 < δ) :
    ∃ cstar : ℝ, 0 < cstar ∧ ∀ (RW : ℕ) (B : ℝ), 0 < B →
    ∃ (c₁₂ C₁₉ : ℝ) (R3 R5 : ℝ → ℝ), 0 < c₁₂ ∧ 0 ≤ C₁₉ ∧ (∀ κp, 0 < R3 κp ∧ 0 < R5 κp) ∧
    ∀ (S : SeqDom) {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
      (hD : GridDirichlet S hM hR ΩD), S.L = L → 3 ≤ S.mM → 27 * ((20 + 2 * RW) * S.L) ≤ S.R →
      4 * (S.L : ℝ) + 2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ) → 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ) →
      10 < S.L ^ S.mT → (∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l) →
      ∀ (P : RetainedPropagatorCorollaryParameters S.L) {θb ϱ : ℝ},
      RetainedTripleSetGeometry (Set.univ : Set (Tor (ellT S.L S.mT))) P θb ϱ (δ / 4) → P.size.m₁ ≤ S.mM →
      ∀ (ccube cE : ℝ) (RX : ℕ) (γ : ℝ), 0 ≤ ccube → ccube ≤ cstar → cE ≤ ccube → 0 ≤ γ →
      ∀ {IH : Type} {ωH : IH → RWalk hD RW} {bH : IH → ℝ}
        {KH : IH → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)},
      IsWalkFamily G (dataKind S) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        B (-1) δ ωH bH KH →
      LieValued G KH → (∀ i Φ f μ x, x ∉ enl (ωH i).first.1 0 → KH i Φ f μ x = 0) → (∀ i, (ωH i).first.2 = 0) →
      ∀ {I0 : Type} {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ}
        {K0 : I0 → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)},
      IsWalkFamily G (dataKind S) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        B (-1) δ ω0 b0 K0 →
      LieValued G K0 → (∀ i Φ f μ x, x ∉ enl (ω0 i).first.1 0 → K0 i Φ f μ x = 0) → (∀ i, (ω0 i).first.2 = 0) →
      ∀ {IT : Type} {ωT : IT → RWalk hD RW} {bT : IT → ℝ}
        {KT : IT → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
          Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)},
      IsWalkFamily G (divKind β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        B 1 δ ωT bT KT →
      LieValued G KT → (∀ i Φ f μ x, x ∉ enl (ωT i).first.1 0 → KT i Φ f μ x = 0) → (∀ i, (ωT i).first.2 = 0) →
      (∀ i, (ωT i).last.2 = 0) →
      (∃ K' : IT → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S),
        (∀ i Φ, KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U))) ∧
        ∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))), (∀ μ x, x ∈ enl (ωT i).last.1 0 → x ∈ bondsOf Ω μ) →
          (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ) →
      (∀ j Φ (f f' : LBond S → Matrix (Fin N) (Fin N) ℂ),
        (∀ c : LBond S, cm c ∈ enl (ωH j).last.1 0 → f c = f' c) → KH j Φ f = KH j Φ f') →
      (∀ j Φ (f f' : LBond S → Matrix (Fin N) (Fin N) ℂ),
        (∀ c : LBond S, cm c ∈ enl (ω0 j).last.1 0 → f c = f' c) → K0 j Φ f = K0 j Φ f') →
      ∀ (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT))) (κp : ℝ), (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m →
      S.Ω (n + 1) = ∅ → m + n ≤ S.mT + S.k → 0 ≤ κp → 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m →
      4 * 3 * Real.log S.L ≤ δ / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      γ * Real.exp (112 * κp) ≤ c₁₂ →
      PFConclusions hG m n Yc κp β B δ (δ / 4) ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ (R3 κp) (R5 κp) ∧
      PFLocalisation hG m n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ (R3 κp) (R5 κp) ∧
      PFMono hG m n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ (R3 κp) (R5 κp) ∧
      PFSplitSrc hG m n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ (R3 κp) (R5 κp) := by
  have hL3 : 3 ≤ L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  set θ := δ / 4 with hθdef
  have hθpos : 0 < θ := by positivity
  obtain ⟨cPair, cAvg, c₆, cTr, CTr, hcP, hcA, hc6p, hcTr, hCTr, hth⟩ :=
    retained_triple_set hG hGc hconn L hL3 β θ hθpos
  obtain ⟨cL, hcL, hLev⟩ := pfLevelConsts_exists G hGc hconn L hL3
  obtain ⟨cJ, rJ, hcJ, hrJ, hRow⟩ := pfRowConsts_exists G hGc hconn L hL3
  obtain ⟨cQ, hcQ0, hQA⟩ := WalkLocalTransports.Qat_small_le G hGc ((L - 1) / 2) (by omega)
  -- the bound `c⋆` of `c_cube`
  set L2 := (L : ℝ) ^ 2 with hL2
  have hL20 : 0 < L2 := by positivity
  set cstar := min (min (min (1 / 512) (1 / (32 * L2))) (min (cPair / (10 * L2)) (cAvg / (10 * L2 ^ 2))))
    (min (min (cAvg / (L * L2)) (c₆ / (L2 * (Real.sqrt N * 10 * L2 + 10 * L2 * L2))))
      (min (min (cL / (10 * L2 ^ 2)) (cL / (L * L2))) (min (min (cJ / (10 * L2 ^ 2)) (cJ / (L * L2))) cQ)))
    with hcstar
  have hden6 : 0 < L2 * (Real.sqrt N * 10 * L2 + 10 * L2 * L2) := by positivity
  have hcs : 0 < cstar := by
    refine lt_min (lt_min (lt_min (by norm_num) (by positivity)) (lt_min (by positivity) (by positivity)))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (lt_min (by positivity) (by positivity))
        (lt_min (lt_min (by positivity) (by positivity)) hcQ0)))
  refine ⟨cstar, hcs, fun RW B hB => ?_⟩
  -- the constants of the triple
  set c1L := (2 : ℝ) ^ 21 * (L : ℝ) ^ 8 * Real.exp (2 * (1 / 4 * (δ / 2))) * (1 / 4 * (δ / 2))⁻¹ ^ 4 with hc1L
  have hc1L0 : 0 ≤ c1L := by positivity
  have hND : (0 : ℝ) ≤ countND RW := by unfold countND; positivity
  set K₀ := (2 + L2 * Real.exp (θ * (4 * L + 2))) * ((L : ℝ) ^ (3 : ℝ) * c1L * (countND RW * B) *
    (Real.exp (16 * L * cstar) + 2)) with hK₀
  have hK₀0 : 0 ≤ K₀ := by
    have : (0 : ℝ) ≤ (L : ℝ) ^ (3 : ℝ) := Real.rpow_nonneg hL0.le _
    positivity
  set BTf : ℝ → ℝ := fun κp => max 1 (K₀ * Real.exp (16 * κp)) with hBTf
  set cB := 4 * Real.exp (8 * θ) + 252 * (N : ℝ) * Real.sqrt N * L * c₆ * ((L : ℝ) ^ 3 * Real.exp (8 * θ * L))
    with hcB
  have hcB1 : 1 ≤ cB := by
    have h1 : 1 ≤ Real.exp (8 * θ) := Real.one_le_exp (by positivity)
    have h2 : 0 ≤ 252 * (N : ℝ) * Real.sqrt N * L * c₆ * ((L : ℝ) ^ 3 * Real.exp (8 * θ * L)) := by positivity
    linarith
  set k := cB * max 1 K₀ with hk
  have hk1 : 1 ≤ k := one_le_mul_of_one_le_of_one_le hcB1 (le_max_left _ _)
  have hk0 : 0 < k := zero_lt_one.trans_le hk1
  set Γ := 5 * (L : ℝ) ^ 4 * (L : ℝ) ^ (2 * β) with hΓ
  have hΓ0 : 0 ≤ Γ := by positivity
  obtain ⟨D₀, hD₀, hD₀p⟩ := pf_D₀ hΓ0 hcTr hCTr hrJ hL0
  obtain ⟨g1, g1', g2, g3, g5, g6⟩ := hD₀p D₀ hD₀.le le_rfl
  -- the constants of `prop:triple-set` at `B_s(κ₁)`, as functions of `κ₁`
  have hth' : ∀ κp : ℝ, ∃ c₄ κ κ' a₅ C₇ : ℝ, 0 < c₄ ∧ 0 < κ ∧ 0 < κ' ∧ 0 < a₅ ∧ 1 ≤ C₇ ∧
      cTr / (cB * BTf κp) ^ 3 ≤ a₅ ∧ C₇ ≤ CTr * (cB * BTf κp) ^ 7 ∧
      4 * a₅ ≤ retainedLinearisingRadius L c₄ κ κ' (cB * BTf κp) ∧
      TripleSetInst hG L β θ cPair cAvg c₆ (BTf κp) (cB * BTf κp) c₄ κ κ' a₅ C₇ := fun κp => by
    obtain ⟨c₄, κ, κ', a₅, C₇, k1, k2, k3, k4, k5, k6, k7, k8, hS⟩ :=
      hth (BTf κp) (8 * θ) (le_max_left _ _) (by linarith)
    exact ⟨c₄, κ, κ', a₅, C₇, k1, k2, k3, k4, k5, k6, k7, k8, fun S hSL ΩD Z Y P θb ϱ εp α₁ γ hGeo hZY hY he1 he2
      ha1 ha2 hc1 hc2 hc3 hγ0 hγ E _ _ _ q₀ V s op hV hs hH hg hev => hS S hSL ΩD Z Y P θb ϱ εp α₁ γ hGeo hZY hY he1
      he2 ha1 ha2 hc1 hc2 hc3 hγ0 hγ E q₀ V s op hV hs hH hg hev⟩
  choose c₄f κf κ'f a₅f C₇f hpr using hth'
  -- `C₁₉`
  set C₁₉ := 2 * (2 + L2 * Real.exp (θ / 2 * (4 * L + 2))) * (CTr * k ^ 7) +
    2 * (countND RW * B * (L : ℝ) ^ 3 * Real.exp (2 * L * (δ / 2)) * c1L) +
    (N : ℝ) * (k * Real.sqrt N * c1L * (36 + 8 * L2 * Real.exp (6 * (θ / 2)))) + 48 * (N : ℝ) * (L : ℝ) ^ 3 + k with hC₁₉
  have t1 : 0 ≤ 2 * (2 + L2 * Real.exp (θ / 2 * (4 * L + 2))) * (CTr * k ^ 7) := by positivity
  have t2 : 0 ≤ 2 * (countND RW * B * (L : ℝ) ^ 3 * Real.exp (2 * L * (δ / 2)) * c1L) := by positivity
  have t3 : 0 ≤ (N : ℝ) * (k * Real.sqrt N * c1L * (36 + 8 * L2 * Real.exp (6 * (θ / 2)))) := by positivity
  have t4 : 0 ≤ 48 * (N : ℝ) * (L : ℝ) ^ 3 := by positivity
  have t5 : 0 ≤ k := hk0.le
  refine ⟨D₀ / k ^ 7, C₁₉, fun κp => retainedLinearisingRadius L (c₄f κp) (κf κp) (κ'f κp) (cB * BTf κp), a₅f,
    div_pos hD₀ (pow_pos hk0 7), by positivity, fun κp => ?_, ?_⟩
  · obtain ⟨-, -, -, h1, -, -, -, h2, -⟩ := hpr κp
    exact ⟨(mul_pos four_pos h1).trans_le h2, h1⟩
  intro S hM hR ΩD hD hSL hM3 hsep hRM4 h12 h10 hnn P θb ϱ hGeo hPm ccube cE RX γ hc0 hcc hcE hγ0 IH ωH bH KH hHf
    hHL hHV hHr I0 ω0 b0 K0 h0f h0L h0V h0r IT ωT bT KT hTf hTL hTV hTr hTl hTfac hHread h0read m n Yc κp hMw hn hmn hκp hδM hlog
    hr hγE
  have hSLr : (S.L : ℝ) = L := by rw [hSL]
  have h4L : 4 < S.L := by omega
  have h28 : 28 ≤ S.L := by omega
  have hR' : 12 * S.L ≤ S.R := by nlinarith only [hsep]
  -- the conditions on `c_cube`
  have hcm : ∀ {a b c : ℝ}, 0 < b → ccube ≤ a / b → c = b → c * ccube ≤ a := fun hb h e => by
    rw [e]; rw [le_div_iff₀ hb] at h; linarith only [h]
  have c1 : ccube ≤ 1 / 512 := hcc.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have c2 : ccube ≤ 1 / (32 * L2) := hcc.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have c3 : ccube ≤ cPair / (10 * L2) :=
    hcc.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have c4 : ccube ≤ cAvg / (10 * L2 ^ 2) :=
    hcc.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have c5 : ccube ≤ cAvg / (L * L2) :=
    hcc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have c6 : ccube ≤ c₆ / (L2 * (Real.sqrt N * 10 * L2 + 10 * L2 * L2)) :=
    hcc.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have c7 : ccube ≤ cL / (10 * L2 ^ 2) :=
    hcc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
  have c8 : ccube ≤ cL / (L * L2) :=
    hcc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))
  have c9 : ccube ≤ cJ / (10 * L2 ^ 2) := hcc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))))
  have c10 : ccube ≤ cJ / (L * L2) := hcc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))
  have c11 : ccube ≤ cQ := hcc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hc512 : ccube ≤ 1 / 512 := c1
  have hc2 : 32 * (S.L : ℝ) ^ 2 * ccube ≤ 1 := by rw [hSLr]; exact hcm (by positivity) c2 rfl
  have hcP1 : 10 * (S.L : ℝ) ^ 2 * ccube ≤ cPair := by rw [hSLr]; exact hcm (by positivity) c3 rfl
  have hcP2 : (S.L : ℝ) ^ 2 * ccube ≤ cPair := by
    have h1 := hcP1; have h2 : 0 ≤ (S.L : ℝ) ^ 2 * ccube := by positivity
    linarith only [h1, h2]
  have hcA1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cAvg := by
    rw [hSLr]
    have h := hcm (b := 10 * L2 ^ 2) (by positivity) c4 rfl
    calc _ = (10 * L2 ^ 2) * ccube := by rw [hL2]; ring
      _ ≤ cAvg := h
  have hcA2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cAvg := by
    rw [hSLr]
    have h := hcm (b := L * L2) (by positivity) c5 rfl
    calc _ = (L * L2) * ccube := by rw [hL2]; ring
      _ ≤ cAvg := h
  have hc6 : Real.sqrt N * (10 * (S.L : ℝ) ^ 2 * ccube) + 10 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * ccube) ≤
      c₆ / (S.L : ℝ) ^ 2 := by
    rw [hSLr, le_div_iff₀ (by positivity)]
    have h := hcm hden6 c6 rfl
    have e : (Real.sqrt N * (10 * (L : ℝ) ^ 2 * ccube) + 10 * (L : ℝ) ^ 2 * ((L : ℝ) ^ 2 * ccube)) * (L : ℝ) ^ 2 =
        L2 * (Real.sqrt N * 10 * L2 + 10 * L2 * L2) * ccube := by rw [hL2]; ring
    rw [e]; exact h
  have hcL1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cL := by
    rw [hSLr]
    have h := hcm (b := 10 * L2 ^ 2) (by positivity) c7 rfl
    calc _ = (10 * L2 ^ 2) * ccube := by rw [hL2]; ring
      _ ≤ cL := h
  have hcL2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cL := by
    rw [hSLr]
    have h := hcm (b := L * L2) (by positivity) c8 rfl
    calc _ = (L * L2) * ccube := by rw [hL2]; ring
      _ ≤ cL := h
  have hcJ1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cJ := by
    rw [hSLr]
    have h := hcm (b := 10 * L2 ^ 2) (by positivity) c9 rfl
    calc _ = (10 * L2 ^ 2) * ccube := by rw [hL2]; ring
      _ ≤ cJ := h
  have hcJ2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cJ := by
    rw [hSLr]
    have h := hcm (b := L * L2) (by positivity) c10 rfl
    calc _ = (L * L2) * ccube := by rw [hL2]; ring
      _ ≤ cJ := h
  have hloc := qXT_localDomains (S := S) (hM := hM) (hR := hR) (N := N) hG (hcE.trans (c1.trans (by norm_num)))
    hcE (c1.trans (by norm_num)) RX γ β
  -- the constants at `κ₁`
  obtain ⟨hc₄, hκ, hκ', ha₅, hC71, ha5, hC7, h4, hinst⟩ := hpr κp
  have hinst' : TripleSetInst hG S.L β θ cPair cAvg c₆ (BTf κp) (cB * BTf κp) (c₄f κp) (κf κp) (κ'f κp) (a₅f κp)
      (C₇f κp) := by rw [hSL]; exact hinst
  have h4' : 4 * a₅f κp ≤ retainedLinearisingRadius S.L (c₄f κp) (κf κp) (κ'f κp) (cB * BTf κp) := by
    rw [hSL]; exact h4
  have hc1S : (S.toContSeq).c1 (1 / 4) (δ / 2) = c1L := by
    show (2 : ℝ) ^ 21 * ((S.L : ℕ) : ℝ) ^ 8 * Real.exp (2 * (1 / 4 * (δ / 2))) * (1 / 4 * (δ / 2))⁻¹ ^ 4 = c1L
    rw [hSLr]
  have hE16 : 1 ≤ Real.exp (16 * κp) := Real.one_le_exp (by positivity)
  have hBT : (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * (Real.exp (16 * κp) * countND RW * B) *
        (Real.exp (16 * S.L * ccube) + 2)) ≤ BTf κp := by
    rw [hc1S, hSLr]
    refine le_trans ?_ (le_max_right _ _)
    have hexp : Real.exp (16 * L * ccube) ≤ Real.exp (16 * L * cstar) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hcc (by positivity))
    have hL3r : (0 : ℝ) ≤ (L : ℝ) ^ (3 : ℝ) := Real.rpow_nonneg hL0.le _
    have hA0 : 0 ≤ (2 + (L : ℝ) ^ 2 * Real.exp (θ * (4 * L + 2))) * ((L : ℝ) ^ (3 : ℝ) * c1L *
        (Real.exp (16 * κp) * countND RW * B)) := by positivity
    calc (2 + (L : ℝ) ^ 2 * Real.exp (θ * (4 * L + 2))) * ((L : ℝ) ^ (3 : ℝ) * c1L *
          (Real.exp (16 * κp) * countND RW * B) * (Real.exp (16 * L * ccube) + 2))
        = (2 + (L : ℝ) ^ 2 * Real.exp (θ * (4 * L + 2))) * ((L : ℝ) ^ (3 : ℝ) * c1L *
          (Real.exp (16 * κp) * countND RW * B)) * (Real.exp (16 * L * ccube) + 2) := by ring
      _ ≤ (2 + (L : ℝ) ^ 2 * Real.exp (θ * (4 * L + 2))) * ((L : ℝ) ^ (3 : ℝ) * c1L *
          (Real.exp (16 * κp) * countND RW * B)) * (Real.exp (16 * L * cstar) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith only [hexp]) hA0
      _ = K₀ * Real.exp (16 * κp) := by rw [hK₀, hL2]; ring
  have hBT1 : 1 ≤ BTf κp := le_max_left _ _
  have hBB : BTf κp ≤ cB * BTf κp := le_mul_of_one_le_left (zero_le_one.trans hBT1) hcB1
  have hB'k : cB * BTf κp ≤ k * Real.exp (16 * κp) := by
    have h1 : BTf κp ≤ max 1 K₀ * Real.exp (16 * κp) := by
      refine max_le ?_ ?_
      · exact (le_max_left 1 K₀).trans (le_mul_of_one_le_right (zero_le_one.trans (le_max_left _ _)) hE16)
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
    calc cB * BTf κp ≤ cB * (max 1 K₀ * Real.exp (16 * κp)) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = k * Real.exp (16 * κp) := by rw [hk]; ring
  have hkD : k ^ 7 * (D₀ / k ^ 7) = D₀ := by field_simp
  have hGamma : 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) = Γ := by rw [hSLr]
  have hcQ : ∀ (T : SeqDom), hS T = hS S → (∀ l, 4 * hS T + 4 ≤ MultiscaleAverages.nn (hS T) T.mT T.k l) →
      ∀ {j : ℕ} {y : Site (SequenceAverages.N0 T)} {μ : Fin 4}, (j, y, μ) ∈ SFBounds.QB T →
      ∀ {j' : ℕ} {Q : Set (Site (SequenceAverages.N0 T))} {U0 : Config N (SequenceAverages.N0 T)}
        {B : Form1 N (SequenceAverages.N0 T)} {α α₁ : ℝ}, 0 ≤ α → 0 ≤ α₁ → α + α₁ ≤ cQ → j ≤ j' + 1 →
      RetainedUnit.SmallWith G T j' Q U0 B α α₁ → ∀ U : Config N (SequenceAverages.N0 T),
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x = AverageHolo.moveC U0 B μ x) →
      (∀ x, dist (T.ef x) (T.ef y) ≤ 2 * sp T.L T.k j → x ∈ Q) → ∀ A : Form1 N (SequenceAverages.N0 T),
      ‖SFBounds.Qat T U A (j, y, μ)‖ ≤ 2 * (((T.L : ℝ) ^ j) ^ 4)⁻¹ * ∑ b ∈ SFBounds.Bq T j y μ, ‖A b.2 b.1‖ :=
    fun T hT => hQA T (hT.trans (by show (S.L - 1) / 2 = (L - 1) / 2; rw [hSL]))
  have hC19a : 2 * (2 + (S.L : ℝ) ^ 2 * Real.exp (θ / 2 * (4 * S.L + 2))) * (CTr * k ^ 7) ≤ C₁₉ := by
    rw [hSLr, ← hL2, hC₁₉]; linarith only [t2, t3, t4, t5]
  have hC19b : 2 * (countND RW * B * (S.L : ℝ) ^ 3 * Real.exp (2 * S.L * (δ / 2)) *
      (S.toContSeq).c1 (1 / 4) (δ / 2)) ≤ C₁₉ := by
    rw [hSLr, hc1S, hC₁₉]; linarith only [t1, t3, t4, t5]
  have hC19c : (N : ℝ) * (k * Real.sqrt N * (S.toContSeq).c1 (1 / 4) (δ / 2) *
      (36 + 8 * (S.L : ℝ) ^ 2 * Real.exp (6 * (θ / 2)))) ≤ C₁₉ := by
    rw [hSLr, hc1S, ← hL2, hC₁₉]; linarith only [t1, t2, t4, t5]
  have hC19d : 48 * (N : ℝ) * (S.L : ℝ) ^ 3 ≤ C₁₉ := by
    rw [hSLr, hC₁₉]; linarith only [t1, t2, t3, t5]
  have hC19k : k ≤ C₁₉ := by
    rw [hC₁₉]; linarith only [t1, t2, t3, t4]
  have hres := pf_conclusions (hD := hD) (RW := RW) (Yc := Yc) hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr
    hθpos.le (le_of_eq (by rw [hθdef]; ring)) h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac
    (walk_expansion_parameters G) h28 hloc hinst' hB hBT P hGeo hPm hR' hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 ha₅ h4'
    (by rw [hSL]; exact hLev) (by rw [hSL]; exact hRow) hrJ hcL1 hcL2 hcJ1 hcJ2 rfl hBT1 hBB hB'k hcTr ha5 hCTr hC7
    hC71 (div_pos hD₀ (pow_pos hk0 7)).le (by rw [hGamma, hkD]; exact g1) (by rw [hGamma, hkD]; exact g1')
    (by rw [hGamma, hkD]; exact g2) (by rw [hkD]; exact g3) (by rw [hGamma, hkD, hSLr]; exact g5)
    (by rw [hkD, hSLr]; exact g6) hγE
    hC19a hC19b hC19c hC19d hC19k hcQ hnn c11
  -- the localisation, at the same constants
  have hlocP := pf_localisation (hD := hD) (RW := RW) (Yc := Yc) hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog
    hr hθpos.le (le_of_eq (by rw [hθdef]; ring)) h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl
    hTfac hHread h0read (walk_expansion_parameters G) h28 hloc hinst' hB hBT P hGeo hPm hR' hc512 hc2 hcP1 hcP2 hcA1
    hcA2 hc6 hγ0 ha₅ h4' (by rw [hSL]; exact hLev) (by rw [hSL]; exact hRow) hrJ hcL1 hcL2 hcJ1 hcJ2 hBT1 hBB hB'k
    hcTr ha5 hCTr hC7 hC71 (div_pos hD₀ (pow_pos hk0 7)).le (by rw [hGamma, hkD]; exact g1)
    (by rw [hGamma, hkD]; exact g1') (by rw [hGamma, hkD]; exact g2) (by rw [hkD]; exact g3)
    (by rw [hGamma, hkD, hSLr]; exact g5) (by rw [hkD, hSLr]; exact g6) hγE hres
  -- the monotonicity in the set of the parameters, at the same constants
  have hmonoP := pf_mono (hD := hD) (RW := RW) (Yc := Yc) hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog
    hr hθpos.le (le_of_eq (by rw [hθdef]; ring)) h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl
    hTfac hHread h0read (walk_expansion_parameters G) h28 hloc hinst' hB hBT P hGeo hPm hR' hc512 hc2 hcP1 hcP2 hcA1
    hcA2 hc6 hγ0 ha₅ h4' (by rw [hSL]; exact hLev) (by rw [hSL]; exact hRow) hrJ hcL1 hcL2 hcJ1 hcJ2 hBT1 hBB hB'k
    hcTr ha5 hCTr hC7 hC71 (div_pos hD₀ (pow_pos hk0 7)).le (by rw [hGamma, hkD]; exact g1)
    (by rw [hGamma, hkD]; exact g1') (by rw [hGamma, hkD]; exact g2) (by rw [hkD]; exact g3)
    (by rw [hGamma, hkD, hSLr]; exact g5) (by rw [hkD, hSLr]; exact g6) hγE hres
  have hsplitS := pf_splitSrc (hD := hD) (RW := RW) (Yc := Yc) hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog
    hr hθpos.le (le_of_eq (by rw [hθdef]; ring)) h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl
    hTfac hHread h0read (walk_expansion_parameters G) h28 hloc hinst' hB hBT P hGeo hPm hR' hc512 hc2 hcP1 hcP2 hcA1
    hcA2 hc6 hγ0 ha₅ h4' (by rw [hSL]; exact hLev) (by rw [hSL]; exact hRow) hrJ hcL1 hcL2 hcJ1 hcJ2 hBT1 hBB hB'k
    hcTr ha5 hCTr hC7 hC71 (div_pos hD₀ (pow_pos hk0 7)).le (by rw [hGamma, hkD]; exact g1)
    (by rw [hGamma, hkD]; exact g1') (by rw [hGamma, hkD]; exact g2) (by rw [hkD]; exact g3)
    (by rw [hGamma, hkD, hSLr]; exact g5) (by rw [hkD, hSLr]; exact g6) hγE hres
  have e : retainedLinearisingRadius S.L (c₄f κp) (κf κp) (κ'f κp) (cB * BTf κp) =
      retainedLinearisingRadius L (c₄f κp) (κf κp) (κ'f κp) (cB * BTf κp) := by rw [hSL]
  rw [e] at hres hlocP hmonoP hsplitS
  exact ⟨hres, hlocP, hmonoP, hsplitS⟩

end WalkFamilies
end CoreLean
