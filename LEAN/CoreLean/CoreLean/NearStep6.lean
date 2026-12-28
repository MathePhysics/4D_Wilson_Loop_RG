module

public import CoreLean.LP4Gb
public import CoreLean.NearIdentity
public import CoreLean.NearTheta

@[expose] public section

/-! # `prop:near-pairs`, NP22: the plaquettes and the current at `τ = 1`

Proof of `prop:near-pairs`, "The plaquettes and the current at `τ = 1`": "So `e^{ia₀𝐡₁} = 𝐔₀^θ` with
`θ ≔ w_{B(0)}^{−1}g_jw_cg` … `‖Ad_θ^{±1}X‖ ⩽ (1 + ½b)‖X‖` … the plaquettes `P₁(p) = Ad_θ(𝐔₀(∂p) − id)` and the current
`J(e^{ia₀𝐡₁}) = Ad_θJ(𝐔₀)`".

At a representative `q = (e^{ia₀A'}U, 𝐉)` whose data `B''(q)` lie in the polydisc of `near_identity`, with the cube's
gauge that of the chart `c₀` (`(𝐔₀)^w = e^{ia₀𝔥}` on the bonds of `□₀`, `𝔥 = 𝓗(B''(q))`, `‖𝔥‖_{∞,*} ⩽ β`):
* `W_j(B_j) = Z^{T_j(Z)}` on the bonds of `□₀`, `Z = e^{ia₀𝔥}` (`near_identity`), and `W_j(B_j) = (e^{ia₀𝓗(B_j)})^{u}`
  with `u` the admissible transformation of the near chart (`nearW`); so `e^{ia₀𝓗(B_j)} = 𝐔₀^θ` there, with
  `θ = u^{−1}T_j(Z)w` (`near_theta`);
* `θ` has its values in `G^c` (`u`: the move clause; `T_j(Z)`: `supported_W_Gc`; `w`: `cube_w_mem_complexified`);
* `T_j(Z)(x) = v(y)^{−1}v(x)` with `v` the admissible transformation of `Z` at the base `id`
  (`blockChainTransport_eq_admissible`), and `u`, `v` are within `C_Aρ` of `id`, `ρ = (1 + |C_mm|K L)β`
  (`admissible_oneC_size`: `a(x)‖𝓗(B_j)‖ ⩽ C_mm‖B_j‖ ⩽ |C_mm|K Lβ` by the chart's bound and `near_dev_facts`, and
  `a(x)‖𝔥‖ ⩽ β` with the spacing of `𝖲_j` at most that of `𝖲_{n+1}`, `vbs_near_le`); so `θ = m·w` with
  `‖m‖, ‖m^{−1}‖ ⩽ (1 + Cβ)³` (`norm_theta_factor_le`).
* `near_theta`. -/

open Set
open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedInteriorParentChain RetainedChainTransport RetainedAxialRepresentative RetainedAdmissiblePair StepCubes

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

open Classical in
/-- **`e^{ia₀𝓗(B_j)} = 𝐔₀^θ` on the bonds of `□₀`, `θ = m·w`** (see the module documentation). -/
theorem near_theta (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r cs C : ℝ, 0 < r ∧ 0 < cs ∧ 0 ≤ C ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (c₀ : CubeChart Q n hn k) {j : ℕ} (hj : j ≤ S.k),
      j ≤ n + 1 → ∀ (c : NearChart S Q n k j hj) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
      (J A' : XBonds S (cube0 S n k) → Mat), (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) →
      ‖CubeChart.B Q n hn k (cubeMkPair n k A' U J)‖ < r →
      (∀ cb, CubeChart.B Q n hn k (cubeMkPair n k A' U J) cb ∈ G.lieC) →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (cubeDerived Q n hn k (cubeMkPair n k A' U J) U).gauge (c₀.w (cubeMkPair n k A' U J) U) μ x =
          expU ((Complex.I * aC S) • c₀.h (cubeMkPair n k A' U J) μ x)) →
    ∀ β : ℝ, 0 < β → β ≤ cs →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) (c₀.h (cubeMkPair n k A' U J)) ≤ β →
      ∃ θ m : Site (SequenceAverages.N0 S) → GLN, (∀ x, θ x ∈ G.complexified) ∧
        (∀ μ y, y ∈ fineSet S (cube0 S n k) → y + unit _ μ ∈ fineSet S (cube0 S n k) →
          nearE (S := S) c (nearBj c₀ j hj (CubeChart.B Q n hn k (cubeMkPair n k A' U J))) μ y =
            ((cubeDerived Q n hn k (cubeMkPair n k A' U J) U).gauge θ) μ y) ∧
        (∀ x, θ x = m x * c₀.w (cubeMkPair n k A' U J) U x) ∧
        ∀ x, ‖(m x : Mat)‖ ≤ (1 + C * β) ^ 3 ∧ ‖(((m x)⁻¹ : GLN) : Mat)‖ ≤ (1 + C * β) ^ 3 := by
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨r₁, hr₁, hId⟩ := near_identity G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cdev, Kd, hcdev, hKd, hDev⟩ := near_dev_facts G hG hGc R₀ P₀ hP₀
  obtain ⟨cA, CA, hcA, hCA, hAdm⟩ := admissible_oneC_size G hGc (hS R₀) hh
  obtain ⟨cW, hcW, hWGc⟩ := supported_W_Gc G hG hGc hComplex (hS R₀) hh
  have hCd := P₀.one_le_C_d
  set ε₀ : ℝ := P₀.C_d * (P₀.aV1' / P₀.C_d') with hε₀def
  have hε₀ : 0 < ε₀ := mul_pos (zero_lt_one.trans_le hCd) (div_pos P₀.aV1'_pos P₀.C_d'_pos)
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  set Kc : ℝ := 1 + |P₀.Cmm| * Kd * L with hKcdef
  have hKc : 1 ≤ Kc := by have : 0 ≤ |P₀.Cmm| * Kd * L := by positivity
                          linarith
  refine ⟨min r₁ (ε₀ / 2), min (cdev / L) (min (cW / L) (cA / Kc)), CA * Kc,
    lt_min hr₁ (by positivity), lt_min (by positivity) (lt_min (by positivity) (by positivity)), by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM n hn k c₀ j hj hjn c U J A' hU hA hBr hBl hgauge β hβ0 hβc hβ
  have e_Cd : Q.P.C_d = P₀.C_d := hSame.2.2.2.2.2.2.1
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  have e_Cmm : Q.P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  have hSLr : (S.L : ℝ) = L := by rw [hLdef]; exact_mod_cast hSL
  have hεQ : Q.P.C_d * cubeEps S Q = ε₀ := by
    unfold cubeEps; rw [e_Cd, e_aV1', e_Cd']
  set q := cubeMkPair n k A' U J with hqdef
  set B'' := CubeChart.B Q n hn k q with hB''def
  -- the identity of step 6 at `B''`
  obtain ⟨-, hsmB, hBlB, hidB⟩ := hId S Q hSL hSame hϱ hM n hn k c₀ hj hjn c B''
    (hBr.trans_le (min_le_left _ _)) hBl
  have hBs : ‖B''‖ < Q.P.C_d * cubeEps S Q := by
    rw [hεQ]; have := hBr.trans_le (min_le_right _ _); linarith
  obtain ⟨hcolT, hRMT, hTh, -, -, hmT, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  -- the layer bound of `𝔥`
  have hlay : ∀ i (b : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)),
      b.val ∈ supportBondSet (nearT S Q n k j hj)
        ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩ SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) →
      sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i * ‖nearHf c₀ j hj B'' b‖ ≤ β :=
    fun i b hb => near_h_layer S Q hn k hj hjn (c₀.hB B'') hβ i b.val hb
  have hfl : ∀ b, nearHf c₀ j hj B'' b ∈ G.lieC := (cube_hB_facts c₀ hj hjn B'' hBs hBl).2.1
  have hLβ : (S.L : ℝ) * β ≤ cdev := by
    rw [hSLr]
    have := hβc.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  obtain ⟨-, hBn, -, -, -, -⟩ := hDev S Q hSL hSame hϱ hM n hn k hj (nearHf c₀ j hj B'') hfl β hβ0 hLβ hlay
  set Bj := nearBj c₀ j hj B'' with hBjdef
  have hBjn : ‖Bj‖ ≤ Kd * ((S.L : ℝ) * β) := hBn
  -- the constant `ρ`
  set ρ : ℝ := Kc * β with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hρc : ρ ≤ cA := by
    have := hβc.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    rw [hρdef]; linarith
  have hβρ : β ≤ ρ := by rw [hρdef]; nlinarith
  have hRM' : 2 * ((nearT S Q n k j hj).L : ℝ) ≤
      (((nearT S Q n k j hj).R * (nearT S Q n k j hj).L ^ (nearT S Q n k j hj).mM : ℕ) : ℝ) := by
    exact_mod_cast hRMT
  have hone : supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
  -- the admissible transformation `u` of the near chart
  obtain ⟨-, -, hAllc⟩ := c.move
  obtain ⟨-, -, hu, -, -, hnorm, -⟩ := hAllc Bj hsmB hBlB
  have h1 := landauValueNorm_nonneg (S := nearT S Q n k j hj) (-3)
    (Ds2 (aC (nearT S Q n k j hj)) (supportedConfigValue (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj))
      (D1 (aC (nearT S Q n k j hj)) (supportedConfigValue (nearT S Q n k j hj)
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj)) (nearH c Bj)))
  have h2 := landauValueNorm_nonneg (S := nearT S Q n k j hj) (-3)
    (fun i => Lap (aC (nearT S Q n k j hj)) (supportedConfigValue (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj)) (nearH c Bj i))
  have hland : landauFieldNorm (S := nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj)) (fun _ => 1) (nearH c Bj) ≤
      Q.P.Cmm * ‖Bj‖ := by
    have hle : landauFieldNorm (S := nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
          (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj)) (fun _ => 1) (nearH c Bj) +
        landauValueNorm (S := nearT S Q n k j hj) (fun _ => 1) (-3)
          (Ds2 (aC (nearT S Q n k j hj)) (supportedConfigValue (nearT S Q n k j hj)
            (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj))
            (D1 (aC (nearT S Q n k j hj)) (supportedConfigValue (nearT S Q n k j hj)
              (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj)) (nearH c Bj))) +
        landauValueNorm (S := nearT S Q n k j hj) (fun _ => 1) (-3)
          (fun i => Lap (aC (nearT S Q n k j hj)) (supportedConfigValue (nearT S Q n k j hj)
            (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj)) (nearH c Bj i)) ≤
        Q.P.Cmm * ‖Bj‖ := hnorm
    linarith only [h1, h2, hle]
  have hvbsu : ∀ μ x, vectorBlockSpacing (nearT S Q n k j hj) x * ‖nearH c Bj μ x‖ ≤ ρ := fun μ x => by
    refine (vbs_le_landau _ _ (nearH c Bj) μ x).trans (hland.trans ?_)
    rw [e_Cmm]
    have h3 : P₀.Cmm * ‖Bj‖ ≤ |P₀.Cmm| * ‖Bj‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
    have h4 : |P₀.Cmm| * ‖Bj‖ ≤ |P₀.Cmm| * (Kd * ((S.L : ℝ) * β)) :=
      mul_le_mul_of_nonneg_left hBjn (abs_nonneg _)
    rw [hSLr] at h4
    have h5 : |P₀.Cmm| * (Kd * (L * β)) = |P₀.Cmm| * Kd * L * β := by ring
    rw [hρdef, hKcdef]
    nlinarith only [h3, h4, h5, hβ0]
  -- the admissible transformation `v` of `Z` at the base `id`
  set Hz := formOf (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearHf c₀ j hj B'')
    with hHzdef
  have hZv : supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearZr c₀ j hj B'') = AverageHolo.moveC RelativeAverage.oneC (aC (nearT S Q n k j hj) • Hz) := by
    rw [nearZr, supportMove_value_formOf, hone]
  have hvbsv : ∀ μ x, vectorBlockSpacing (nearT S Q n k j hj) x * ‖Hz μ x‖ ≤ ρ := fun μ x => by
    refine le_trans ?_ hβρ
    simp only [hHzdef, formOf]
    split_ifs with hb
    · have h3 := vbs_near_le S Q hn k hj hjn x
      have h4 := vbs_le_landau (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (c₀.hB B'') μ x
      exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans (h4.trans hβ)
    · rw [norm_zero, mul_zero]; exact hβ0.le
  -- `θ`
  let u := fun x => principalAdmissibleTransformation (nearT S Q n k j hj) .mean
    (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj))
    (AverageHolo.moveC (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj)) (aC (nearT S Q n k j hj) • nearH c Bj)) x
  let T := blockChainTransport (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
    (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearZr c₀ j hj B''))
  let w := c₀.w q U
  let au := admissibleTransformation (nearT S Q n k j hj) .mean RelativeAverage.oneC
    (AverageHolo.moveC RelativeAverage.oneC (aC (nearT S Q n k j hj) • nearH c Bj))
  let av := admissibleTransformation (nearT S Q n k j hj) .mean RelativeAverage.oneC
    (AverageHolo.moveC RelativeAverage.oneC (aC (nearT S Q n k j hj) • Hz))
  have hu_eq : ∀ x, u x = au x := fun x => by
    have h := (hAdm (nearT S Q n k j hj) hTh hRM' (nearH c Bj) ρ hρ0 hρc hvbsu x).2.2
    simp only [u, au]
    rw [hone]
    exact h
  have hT_eq : ∀ x, T x = (av (SFCov.ups (hS (nearT S Q n k j hj)) (nearT S Q n k j hj).mT (nearT S Q n k j hj).k
      (determiningBlockOfFine (nearT S Q n k j hj) x).val.1
      (crd (nearT S Q n k j hj) (determiningBlockOfFine (nearT S Q n k j hj) x).val.1
        (determiningBlockOfFine (nearT S Q n k j hj) x).val.2)))⁻¹ * av x := fun x => by
    simp only [T, av]
    rw [hZv]
    exact blockChainTransport_eq_admissible _ _ x
  let θ := fun x => (u x)⁻¹ * T x * w x
  let m := fun x => (u x)⁻¹ * T x
  refine ⟨θ, m, fun x => ?_, fun μ y hy hy' => ?_, fun x => rfl, fun x => ?_⟩
  · -- `θ ∈ G^c`
    have hT : T x ∈ G.complexified := by
      have hPl0 : ∀ i μ ν x', μ ≠ ν → PlaqIn ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
          SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) μ ν x' →
          hs ((plaq (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
            (nearOne S Q n k j hj)) μ ν x' : Mat) - 1) ≤ 0 * (a0 (nearT S Q n k j hj) /
              sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i) ^ 2 := fun i μ ν x' _ _ => by
        rw [hone, LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero, zero_mul]
      have hLW : ((nearT S Q n k j hj).L : ℝ) * β ≤ cW := by
        change (S.L : ℝ) * β ≤ cW
        rw [hSLr]
        have := hβc.trans ((min_le_right _ _).trans (min_le_left _ _))
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      exact hWGc (nearT S Q n k j hj) hTh hmT _ hcolT hRMT (nearOne S Q n k j hj) (fun _ => G.carrier.one_mem)
        (nearHf c₀ j hj B'') hfl 0 β le_rfl hβ0 (by rw [mul_zero]; exact hcW.le) hLW hPl0 hlay x
    exact G.complexified.mul_mem (G.complexified.mul_mem (G.complexified.inv_mem (hu x).2) hT)
      (cube_w_mem_complexified hG hComplex c₀ hU J hA hBs hBl x)
  · -- `e^{ia₀𝓗(B_j)} = 𝐔₀^θ` on the bonds of `□₀`
    have hb : (y : Site (SequenceAverages.N0 S)) ∈ bondsOf (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) μ :=
      ⟨hy, hy'⟩
    have hW := hidB ⟨(μ, y), hb⟩
    have hW' : nearW (S := S) c Bj μ y = T y * nearZr c₀ j hj B'' ⟨(μ, y), hb⟩ * (T (y + unit _ μ))⁻¹ :=
      Units.ext (by rw [Units.val_mul, Units.val_mul]; exact hW)
    have hWE : nearW (S := S) c Bj μ y = u y * nearE (S := S) c Bj μ y * (u (y + unit _ μ))⁻¹ := rfl
    have hZ : nearZr c₀ j hj B'' ⟨(μ, y), hb⟩ = w y * cubeDerived Q n hn k q U μ y * (w (y + unit _ μ))⁻¹ := by
      have hg := hgauge μ y hb
      change expU ((Complex.I * aC S) • c₀.hB B'' μ y) * (1 : GLN) = _
      rw [mul_one]
      exact hg.symm
    rw [hWE, hZ] at hW'
    change nearE (S := S) c Bj μ y = θ y * cubeDerived Q n hn k q U μ y * (θ (y + unit _ μ))⁻¹
    calc nearE (S := S) c Bj μ y
        = (u y)⁻¹ * (u y * nearE (S := S) c Bj μ y * (u (y + unit _ μ))⁻¹) * u (y + unit _ μ) := by group
      _ = (u y)⁻¹ * (T y * (w y * cubeDerived Q n hn k q U μ y * (w (y + unit _ μ))⁻¹) *
            (T (y + unit _ μ))⁻¹) * u (y + unit _ μ) := by rw [hW']
      _ = θ y * cubeDerived Q n hn k q U μ y * (θ (y + unit _ μ))⁻¹ := by
        show _ = ((u y)⁻¹ * T y * w y) * cubeDerived Q n hn k q U μ y *
          ((u (y + unit _ μ))⁻¹ * T (y + unit _ μ) * w (y + unit _ μ))⁻¹
        group
  · -- the bounds of `m`
    have hbu := hAdm (nearT S Q n k j hj) hTh hRM' (nearH c Bj) ρ hρ0 hρc hvbsu x
    have hbx := hAdm (nearT S Q n k j hj) hTh hRM' Hz ρ hρ0 hρc hvbsv x
    have hby := hAdm (nearT S Q n k j hj) hTh hRM' Hz ρ hρ0 hρc hvbsv
      (SFCov.ups (hS (nearT S Q n k j hj)) (nearT S Q n k j hj).mT (nearT S Q n k j hj).k
        (determiningBlockOfFine (nearT S Q n k j hj) x).val.1
        (crd (nearT S Q n k j hj) (determiningBlockOfFine (nearT S Q n k j hj) x).val.1
          (determiningBlockOfFine (nearT S Q n k j hj) x).val.2))
    have hm : m x = (au x)⁻¹ * ((av (SFCov.ups (hS (nearT S Q n k j hj)) (nearT S Q n k j hj).mT
        (nearT S Q n k j hj).k (determiningBlockOfFine (nearT S Q n k j hj) x).val.1
        (crd (nearT S Q n k j hj) (determiningBlockOfFine (nearT S Q n k j hj) x).val.1
          (determiningBlockOfFine (nearT S Q n k j hj) x).val.2)))⁻¹ * av x) := by
      simp only [m]
      rw [hu_eq x, hT_eq x]
    have hCρ : CA * ρ = CA * Kc * β := by rw [hρdef]; ring
    rw [hm, ← hCρ]
    exact norm_theta_factor_le hbu.1 hbu.2.1 hby.1 hby.2.1 hbx.1 hbx.2.1

end RetainedSmallField
end CoreLean

end
