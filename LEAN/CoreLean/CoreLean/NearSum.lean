module

public import CoreLean.NearGeom
public import CoreLean.RetainedBackgroundDirection
public import CoreLean.SFGeometry
public import CoreLean.NearSecond
public import CoreLean.NearTaylor

@[expose] public section

/-! # `prop:near-pairs`, NP11: the decay over the cube side

Proof of `prop:near-pairs`, the estimate of `Σ`: "`e^{−δ₂(ML^m−2)/4} ⩽ L^{−(m+1)}` for `m = n − j ⩾ 0`, since
`ML^m ⩾ M(m + 1)` and `δ₂(M − 2) ⩾ 4 log L` by Definition `def:block-size`."

In the setting the rate of the background field is `δ₂ = P.δ` (`PairSetting.layer_δ₂`), and `δ₂(M − 2) ⩾ 4 log L`
follows from the layer condition `8 log L ⩽ 27δ_⋆M_c`, `δ_⋆ ⩽ δ₂/4` (`eq:layer-condition`, `LayerConditionData`), and
`M ⩾ 2(27 + L)M_c ⩾ 54M_c`: `δ₂(M − 2) ⩾ δ₂M/2 ⩾ 27δ₂M_c ⩾ 32 log L` (`near_rate_log`). Then
`(δ₂/4)(ML^m − 2) ⩾ (δ₂/4)(m + 1)(M − 2) ⩾ (m + 1)log L` (`near_decay_le`).
* `near_rate_log`, `near_decay_le`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes PairConcrete RetainedVariational WalkLocal
  SequenceOperators LatticePaths BlockFormDirichlet SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`δ₂(M − 2) ⩾ 4 log L`** for the rate `δ₂ = P.δ` of the background field and `M = L^{m_M}`. -/
theorem near_rate_log {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) :
    4 * Real.log S.L ≤ Q.P.δ * ((S.L : ℝ) ^ S.mM - 2) := by
  have hC := Q.isMc.1
  have h8 : 8 * Real.log S.L ≤ 27 * Q.layer.δStar * (S.L : ℝ) ^ Q.mc := hC.2.1
  have hstar : Q.layer.δStar ≤ (1 / 4) * Q.P.δ := by
    unfold LayerConditionData.δStar
    rw [← Q.layer_δ₂]
    exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  have hδ := Q.P.δ_pos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hlog : 0 ≤ Real.log S.L := Real.log_nonneg hL1
  have hmc1 : (1 : ℝ) ≤ (S.L : ℝ) ^ Q.mc := one_le_pow₀ hL1
  have hM' : 2 * (27 + (S.L : ℝ)) * (S.L : ℝ) ^ Q.mc ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
  have h54 : 54 * (S.L : ℝ) ^ Q.mc ≤ (S.L : ℝ) ^ S.mM := by nlinarith only [hM', hmc1, hL1]
  have hstar' : 27 * Q.layer.δStar * (S.L : ℝ) ^ Q.mc ≤ 27 * ((1 / 4) * Q.P.δ) * (S.L : ℝ) ^ Q.mc := by
    have : 0 ≤ (S.L : ℝ) ^ Q.mc := by positivity
    nlinarith only [hstar, this]
  -- `δ₂M_c ⩾ (32/27)log L` and `M − 2 ⩾ M/2 ⩾ 27M_c`
  nlinarith only [h8, hstar', h54, hδ, hlog, hmc1]

/-- **`e^{−(δ₂/4)(ML^m − 2)} ⩽ L^{−(m+1)}`.** -/
theorem near_decay_le {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (m : ℕ) :
    Real.exp (-(Q.P.δ / 4) * ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ m - 2)) ≤ ((S.L : ℝ) ^ (m + 1))⁻¹ := by
  have hlog4 := near_rate_log Q hM
  have hδ := Q.P.δ_pos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL0 : (0 : ℝ) < S.L := by linarith
  have hlog : 0 ≤ Real.log S.L := Real.log_nonneg hL1
  -- `L^m ⩾ m + 1`
  have hLm : (m : ℝ) + 1 ≤ (S.L : ℝ) ^ m := by
    have h3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have hB := one_add_mul_le_pow (show (-2 : ℝ) ≤ (S.L : ℝ) - 1 by linarith) m
    rw [add_sub_cancel] at hB
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith only [hB, h3, hm0]
  have hM2 : (2 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by
    have hmc1 : (1 : ℝ) ≤ (S.L : ℝ) ^ Q.mc := one_le_pow₀ hL1
    have hM' : 2 * (27 + (S.L : ℝ)) * (S.L : ℝ) ^ Q.mc ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
    nlinarith only [hM', hmc1, hL1]
  -- `ML^m − 2 ⩾ (m + 1)(M − 2)`
  have hkey : ((m : ℝ) + 1) * ((S.L : ℝ) ^ S.mM - 2) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ m - 2 := by
    nlinarith only [hLm, hM2]
  have hexp : ((m : ℝ) + 1) * Real.log S.L ≤ (Q.P.δ / 4) * ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ m - 2) := by
    have h1 : ((m : ℝ) + 1) * (4 * Real.log S.L) ≤ ((m : ℝ) + 1) * (Q.P.δ * ((S.L : ℝ) ^ S.mM - 2)) :=
      mul_le_mul_of_nonneg_left hlog4 (by positivity)
    nlinarith only [h1, hkey, hδ]
  rw [← Real.exp_log (pow_pos hL0 (m + 1)), ← Real.exp_neg, Real.exp_le_exp, Real.log_pow]
  push_cast
  linarith only [hexp]

/-- **`r₁(½, δ') ⩽ RM`** on `T_j` for every rate `δ' ⩾ δ_⋆/8`, in particular for `δ/2` (as `cube_r1_le`). -/
theorem near_r1_le {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    {j : ℕ} (hj : j ≤ S.k) {δ' : ℝ} (hδ' : (1 / 8) * Q.layer.δStar ≤ δ') :
    ((nearT S Q n k j hj).toContSeq).r1 (1 / 2) δ' ≤
      (((nearT S Q n k j hj).R * (nearT S Q n k j hj).L ^ (nearT S Q n k j hj).mM : ℕ) : ℝ) := by
  obtain ⟨-, hlog, hr1, -⟩ := Q.isMc.1
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hlogL : 0 < Real.log S.L := Real.log_pos (by linarith only [hL3])
  have hMc : 0 < (S.L : ℝ) ^ Q.mc := by positivity
  have hstar : 0 < Q.layer.δStar := by
    by_contra h
    push Not at h
    have : 27 * Q.layer.δStar * (S.L : ℝ) ^ Q.mc ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [h]) hMc.le
    linarith only [hlog, this, hlogL]
  have hanti := blockR1_anti S.Lpos (by norm_num : (0 : ℝ) < 1 / 2) (mul_pos (by norm_num) hstar) le_rfl hδ'
  have hRM : (((nearT S Q n k j hj).R * (nearT S Q n k j hj).L ^ (nearT S Q n k j hj).mM : ℕ) : ℝ) =
      27 * (S.L : ℝ) ^ Q.mc := by
    change ((27 * S.L ^ (Q.mc - Q.P.m₁) * S.L ^ Q.P.m₁ : ℕ) : ℝ) = _
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel Q.m₁_le]
    push_cast; ring
  rw [hRM]
  exact hanti.trans hr1

/-- `δ_⋆/8 ⩽ δ/2`. -/
theorem near_star_le {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) :
    (1 / 8) * Q.layer.δStar ≤ Q.P.δ / 2 := by
  have hδ := Q.P.δ_pos
  rw [← Q.layer_δ₂] at hδ ⊢
  unfold LayerConditionData.δStar
  have h1 : min Q.layer.δ₀ (min Q.layer.δ₁ Q.layer.δ₂) ≤ Q.layer.δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  linarith only [h1, hδ]

/-- **`A(0) = 𝔥`** where `a₀‖𝔥‖ < 1/4`. -/
theorem nearA_zero (S : SeqDom) (h : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (hh : a0 S * ‖h μ x‖ < 1 / 4) : nearA h 0 μ x = h μ x := by
  have ha := a0_pos S
  have hn : ‖aC S‖ = a0 S := by
    show ‖((a0 S : ℝ) : ℂ)‖ = a0 S
    rw [Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hne : aC S ≠ 0 := by rw [← norm_ne_zero_iff, hn]; exact ha.ne'
  rw [nearA_eq_psi, show (0 : Form1 N (SequenceAverages.N0 S)) μ x = 0 from rfl, smul_zero,
    psi_zero_left (by rw [norm_smul, hn]; exact hh), smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- **The data `e^{ia₀A(𝐀)}` restricted to `□₀` are the move of the trivial configuration by `A(𝐀)`.** -/
theorem nearB_move {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    {j : ℕ} (hj : j ≤ S.k) (h A : Form1 N (SequenceAverages.N0 S)) :
    restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A)) =
      supportMove (nearOne S Q n k j hj) (fun b => nearA h A b.val.1 b.val.2) := by
  funext b
  show expU (Complex.I • (aC S • nearA h A b.val.1 b.val.2)) * 1 =
    expU ((Complex.I * aC (nearT S Q n k j hj)) • nearA h A b.val.1 b.val.2) * 1
  rw [smul_smul]
  rfl

/-- **A layer bond of the scale `0` is far from `□^{∼3}`**: its first end is not in `Ω₁(𝖲_j) ⊃ □^{∼4}`, and the points
within the cube side `s` of `□^{∼3}` lie in `□^{∼4}` (`mem_tilde_of_near`). -/
theorem near_scale_zero_far {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    {j : ℕ} (hj : j ≤ S.k) (hj1 : 1 ≤ j) (c : LBond (nearT S Q n k j hj)) (hc : c.scale = 0)
    {z : Tor (ellT S.L S.mT)} (hz : z ∈ cube3 S n k) :
    gridSide S (S.L ^ S.mM) n ≤ dist c.val.2.1 z := by
  by_contra hlt
  push Not at hlt
  have hs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hpE := WalkFamilies.ellT_eq_grid S (by omega : n ≤ S.k)
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have h4 : c.val.2.1 ∈ cube4 S n k := by
    have h3 := mem_tilde_of_near S hs hM0 hpE (cube3_isCubeUnion S n k) hz hlt
    have e4 : cube4 S n k = tilde S (gridSide S (S.L ^ S.mM) n) (cube3 S n k) :=
      Function.iterate_succ_apply' _ _ _
    rw [e4]; exact h3
  -- `□^{∼4} ⊂ Ω_{n+1}(□₀) ⊂ Ω₁(□₀) = Ω₁(𝖲_j)`
  have htop := cube4_subset_top S (by omega) k Q.m₁_le hM h4
  have hD := (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)).Ω_anti (show 1 ≤ n + 1 by omega)
  rw [minimalSeq_Ω hn Q.mc_le le_rfl, minimalSeq_Ω hn Q.mc_le (show 1 ≤ n + 1 by omega)] at hD
  have h1 : c.val.2.1 ∈ (nearT S Q n k j hj).Ω 1 := by
    show c.val.2.1 ∈ (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)).Ω 1
    rw [minimalSeq_Ω hj Q.mc_le hj1]
    exact hD htop
  have hnot := c.property.2.2.2.1
  change c.val.2.1 ∉ (nearT S Q n k j hj).Ω (c.scale + 1) at hnot
  rw [hc] at hnot
  exact hnot h1

/-- `a₀‖𝔥(x)‖ ⩽ ‖𝔥‖_{∞,*}` at every site (`le_landauValueNorm`, `spacing_le_of_sc` at the scale `0`). -/
theorem a0_h_le {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) (h : Form1 N (SequenceAverages.N0 S)) {β : ℝ}
    (hβ : landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
      (fun _ => 1) h ≤ β) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : a0 S * ‖h μ x‖ ≤ β := by
  let D := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)
  have hs := spacing_le_of_sc D (Nat.zero_le (D.toDomSeq.sc x))
  rw [pow_zero, mul_one] at hs
  have hle := le_landauValueNorm (S := D) (fun _ => 1) (-1) h μ x
  rw [neg_neg, Real.rpow_one] at hle
  simp only [landauSiteWeight, one_mul] at hle
  calc a0 S * ‖h μ x‖ ≤ vectorBlockSpacing D x * ‖h μ x‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    _ ≤ _ := hle
    _ ≤ landauFieldNorm (S := D) (fun _ _ => 1) (fun _ => 1) h := le_max_left _ _
    _ ≤ β := hβ

open Classical in
/-- **The data `B(0)` at a near bond**: at a layer bond of `T_j` of the scale `⩾ 1` whose region lies in `□^{∼4}`,
`‖B(0)(c)‖ ⩽ K·L(a_j/a_{n+1})β`, where `‖𝔥‖_{∞,*} ⩽ β` and `a_{n+1}‖𝔥‖ ⩽ β` on `□^{∼4}` (`supportDeviation_local` at the
trivial real part with the form `A(0) = 𝔥`, whose layer bounds on the region are `a_i‖𝔥‖ ⩽ a_j‖𝔥‖ ⩽ (a_j/a_{n+1})β`). -/
theorem near_term_near (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h₀ : ℕ) (hh : 1 ≤ h₀) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), hS S = h₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k), j ≤ n →
    ∀ (h : Form1 N (SequenceAverages.N0 S)) (β : ℝ), 0 < β → 32 * β ≤ 1 → (S.L : ℝ) * β ≤ c →
      K * ((S.L : ℝ) * β) < Real.log 2 → (∀ μ x, h μ x ∈ G.lieC) →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ β →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ β →
    ∀ cb ∈ retainedLayerBonds (nearT S Q n k j hj)
        (SeqDom.ef (nearT S Q n k j hj) '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)), 1 ≤ cb.scale →
      (∀ b ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2,
        S.ef b.2 ∈ cube4 S n k ∧ S.ef (b.2 + unit _ b.1) ∈ cube4 S n k) →
      ‖nearB Q n k j hj h 0 cb‖ ≤ K * ((S.L : ℝ) * (sp S.L S.k j / sp S.L S.k (n + 1) * β)) := by
  obtain ⟨c, K, hc, hK, hD⟩ := supportDeviation_local G hG hGc h₀ hh
  refine ⟨c, K, hc, hK, ?_⟩
  intro S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h β hβ hβ32 hLc hlog hhl hland hsup cb hcb hsc hreg
  obtain ⟨hcol, hRM, hempty⟩ := near_seq_facts S Q hR₂2 hM hϱ hn k hj
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hratio : sp S.L S.k j / sp S.L S.k (n + 1) ≤ 1 :=
    (div_le_one hspn).2 (sp_mono (S := S) (by omega))
  have hαpos : 0 < sp S.L S.k j / sp S.L S.k (n + 1) * β := by positivity
  have hαβ : sp S.L S.k j / sp S.L S.k (n + 1) * β ≤ β := by
    calc _ ≤ 1 * β := mul_le_mul_of_nonneg_right hratio hβ.le
      _ = β := one_mul β
  have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  -- `a₀‖𝔥‖ ⩽ β ⩽ 1/32` everywhere
  have hh32 : ∀ μ x, a0 S * ‖h μ x‖ ≤ 1 / 32 := fun μ x =>
    (a0_h_le Q hn k h hland μ x).trans (by linarith only [hβ32])
  -- the form `A(0) = 𝔥` on the bonds of `□₀`
  let A' : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) → Mat :=
    fun b => nearA h 0 b.val.1 b.val.2
  have hA'eq : ∀ b, A' b = h b.val.1 b.val.2 := fun b =>
    nearA_zero S h _ _ (lt_of_le_of_lt (hh32 _ _) (by norm_num))
  have hA'l : ∀ b, A' b ∈ G.lieC := fun b => by rw [hA'eq]; exact hhl _ _
  -- the layer bounds on the region
  have hloc : ∀ i (b : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)),
      b.val ∈ supportBondSet (nearT S Q n k j hj) ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
        (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) →
      b.val ∈ regionBonds (nearT S Q n k j hj) cb.scale cb.val.2.1 cb.val.2.2 →
      sp S.L S.k i * ‖A' b‖ ≤ sp S.L S.k j / sp S.L S.k (n + 1) * β := by
    intro i b hb hr
    have hij : i ≤ j := by
      by_contra hlt
      have := hb.1.1
      rw [show (nearT S Q n k j hj).Ω i = ∅ from hempty i (by omega)] at this
      exact this
    have h4 := hreg b.val hr
    have hb4 : b.val.2 ∈ bondsOf (fineSet S (cube4 S n k)) b.val.1 := ⟨h4.1, h4.2⟩
    have hs4 : ‖h b.val.1 b.val.2‖ ≤ sup1On S (cube4 S n k) h :=
      le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S (cube4 S n k)) q.1)
        (f := fun q => ‖h q.1 q.2‖) (a := b.val) hb4
    rw [hA'eq]
    have hn4 : sp S.L S.k (n + 1) * ‖h b.val.1 b.val.2‖ ≤ β :=
      (mul_le_mul_of_nonneg_left hs4 hspn.le).trans hsup
    calc sp S.L S.k i * ‖h b.val.1 b.val.2‖ ≤ sp S.L S.k j * ‖h b.val.1 b.val.2‖ :=
          mul_le_mul_of_nonneg_right (sp_mono (S := S) hij) (norm_nonneg _)
      _ = sp S.L S.k j / sp S.L S.k (n + 1) * (sp S.L S.k (n + 1) * ‖h b.val.1 b.val.2‖) := by
          field_simp
      _ ≤ sp S.L S.k j / sp S.L S.k (n + 1) * β := mul_le_mul_of_nonneg_left hn4 (by positivity)
  -- the trivial real part
  have hone := nearOne_value S Q n k j hj
  have hPl : ∀ i μ ν x, μ ≠ ν → PlaqIn ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) μ ν x →
      hs ((plaq (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (nearOne S Q n k j hj)) μ ν x : Mat) - 1) ≤ 0 * (a0 S / sp S.L S.k i) ^ 2 := by
    intro i μ ν x _ _
    rw [hone]
    exact plaq_one_le S μ ν x le_rfl i
  unfold nearB
  rw [nearB_move]
  exact hD (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k) hSh hcol hRM hmT
    (nearOne S Q n k j hj) (fun b => by rw [show nearOne S Q n k j hj b = 1 from rfl]; exact G.carrier.one_mem)
    A' hA'l 0 _ le_rfl hαpos (by rw [mul_zero]; exact hc.le)
    ((mul_le_mul_of_nonneg_left hαβ hL0).trans hLc)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hαβ hL0) hK) hlog)
    hPl cb hcb hsc hloc

open Classical in
/-- **The sum over the layer bonds with near and far terms**: if the bonds `c` with `P c` carry weights at most `A` and
the others weights at most `B` and lie at a weighted distance at least `D` from `y`, then
`Σ_c e^{−(δ/2)d(y, c)}b(c) ⩽ 8c₁(½, δ/2)(A + Be^{−(δ/4)D})` (`retained_background_bond_summation` at the rate `δ/2`, for
all bonds and for the far ones). -/
theorem near_far_sum (T : SeqDom) {δ : ℝ} (hδ : 0 < δ) (hRM : T.L ≤ T.R * T.L ^ T.mM)
    (hSum : (T.toContSeq).r1 (1 / 2) (δ / 2) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ)) (y : Bp T)
    (P : LBond T → Prop) (b : LBond T → ℝ) {A B D : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hnear : ∀ c, P c → b c ≤ A) (hfar : ∀ c, ¬ P c → b c ≤ B ∧ D ≤ T.dF y.val (BlockFormDirichlet.LayerBump.initialFine T c)) :
    ∑ c, Real.exp (-(δ / 2) * T.dF y.val (BlockFormDirichlet.LayerBump.initialFine T c)) * b c ≤
      8 * (T.toContSeq).c1 (1 / 2) (δ / 2) * (A + B * Real.exp (-(δ / 4) * D)) := by
  have hδ2 : 0 < δ / 2 := by positivity
  let e : LBond T → ℝ := fun c => Real.exp (-(δ / 2) * T.dF y.val (BlockFormDirichlet.LayerBump.initialFine T c))
  have he : ∀ c, 0 ≤ e c := fun c => (Real.exp_pos _).le
  have hc1 : 0 ≤ 8 * (T.toContSeq).c1 (1 / 2) (δ / 2) := by
    have h := retained_background_bond_summation T hδ2 hRM hSum ∅ y
    simp only [Finset.sum_empty] at h
    exact le_trans le_rfl (by
      have := Real.exp_pos (-(δ / 2 / 2) * retainedDirectionDistance T ∅ y.val)
      by_contra hneg; push Not at hneg
      nlinarith only [h, this, hneg])
  -- the far bonds
  let far : Finset (LBond T) := Finset.univ.filter fun c => ¬ P c
  -- all bonds
  have hall := retained_background_bond_summation T hδ2 hRM hSum Finset.univ y
  have hdist0 : 0 ≤ retainedDirectionDistance T Finset.univ y.val :=
    Real.sInf_nonneg (by rintro _ ⟨c, -, rfl⟩; exact T.dF_nonneg _ _)
  have hall' : ∑ c, e c ≤ 8 * (T.toContSeq).c1 (1 / 2) (δ / 2) := by
    refine hall.trans ?_
    have : Real.exp (-(δ / 2 / 2) * retainedDirectionDistance T Finset.univ y.val) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith only [hdist0, hδ])
    nlinarith only [this, hc1]
  have hfar' : ∑ c ∈ far, e c ≤ 8 * (T.toContSeq).c1 (1 / 2) (δ / 2) * Real.exp (-(δ / 4) * D) := by
    rcases Finset.eq_empty_or_nonempty far with h0 | hne
    · rw [h0, Finset.sum_empty]; positivity
    · refine (retained_background_bond_summation T hδ2 hRM hSum far y).trans ?_
      have hmin : D ≤ retainedDirectionDistance T far y.val := by
        refine le_csInf ((Finset.coe_nonempty.2 hne).image _) ?_
        rintro _ ⟨c, hc, rfl⟩
        exact (hfar c (Finset.mem_filter.1 hc).2).2
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc1
      have : δ / 2 / 2 = δ / 4 := by ring
      rw [this]; nlinarith only [hmin, hδ]
  -- the split
  have hsplit : ∀ c, e c * b c ≤ A * e c + B * (if ¬ P c then e c else 0) := fun c => by
    by_cases hp : P c
    · simp only [hp, not_true_eq_false, ite_false, mul_zero, add_zero]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hnear c hp) (he c)
    · simp only [hp, not_false_eq_true, ite_true]
      have h1 := (hfar c hp).1
      nlinarith only [h1, he c, hA]
  calc ∑ c, e c * b c ≤ ∑ c, (A * e c + B * (if ¬ P c then e c else 0)) := Finset.sum_le_sum fun c _ => hsplit c
    _ = A * ∑ c, e c + B * ∑ c ∈ far, e c := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_filter]
    _ ≤ A * (8 * (T.toContSeq).c1 (1 / 2) (δ / 2)) +
        B * (8 * (T.toContSeq).c1 (1 / 2) (δ / 2) * Real.exp (-(δ / 4) * D)) :=
        add_le_add (mul_le_mul_of_nonneg_left hall' hA) (mul_le_mul_of_nonneg_left hfar' hB)
    _ = _ := by ring

/-- **The weighted distance of `𝖲_j` is at least the distance over `a_j`** (`lem:distance`, `dF_ge_dinf` with
`Ω_{j+1}(𝖲_j) = ∅`). -/
theorem near_dF_ge_dist {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (hR₂2 : 2 ≤ Q.P.R₂)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k) (c : LBond (nearT S Q n k j hj))
    (y' : Site (SequenceAverages.N0 S)) :
    dist c.val.2.1 (S.ef y') / sp S.L S.k j ≤
      (nearT S Q n k j hj).dF y' (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) c) := by
  obtain ⟨-, -, hempty⟩ := near_seq_facts S Q hR₂2 hM hϱ hn k hj
  have hD := Lattices.SeqDom.dF_ge_dinf (nearT S Q n k j hj) (hempty (j + 1) (by omega)) y'
    (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) c)
  have hdist := WalkFamilies.dist_ef_le_dinf (S := nearT S Q n k j hj) y'
    (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) c)
  have hpe : (nearT S Q n k j hj).ef (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) c) =
      c.val.2.1 := BlockFormDirichlet.LayerBump.ef_initialFine _ _
  rw [hpe] at hdist
  have hdc : dist c.val.2.1 (S.ef y') = dist (S.ef y') c.val.2.1 := dist_comm _ _
  have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * eta S.L S.k := rfl
  have heta := eta_pos (k := S.k) S.Lpos
  have hLj : (0 : ℝ) < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  refine le_trans (le_of_eq ?_) hD
  change dist c.val.2.1 (S.ef y') / sp S.L S.k j =
    (Blocks.dinf y' (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) c) : ℝ) / (S.L : ℝ) ^ j
  have hdist' : dist (S.ef y') c.val.2.1 =
      (Blocks.dinf y' (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) c) : ℝ) * eta S.L S.k := hdist
  rw [hdc, hdist', hsp]
  field_simp

open Classical in
/-- **`Σ ⩽ C(a_j/a_{n+1})β`** (the estimate of `Σ` in "The field at the data `τB(0)`"): for a point `y` of the determining
set of `𝖲_j` in `□^{∼3}`, `Σ_c e^{−(δ/2)d_j(y, c)}‖B(0)(c)‖ ⩽ 8c₁(½, δ/2)·11KL(a_j/a_{n+1})β`, where `‖𝔥‖_{∞,*} ⩽ β`
and `a_{n+1}‖𝔥‖ ⩽ β` on `□^{∼4}`: the near bonds by `near_term_near`, the far ones (of the scale `0`, or with the region
not in `□^{∼4}`) by `nearB_bound` and their distance `ML^{n−j} − 2` (`near_scale_zero_far`, `near_far_dF`), and
`e^{−(δ/4)(ML^{n−j} − 2)} ⩽ L^{−(n−j+1)} = a_j/a_{n+1}` (`near_decay_le`), summed by `near_far_sum`. -/
theorem near_sigma (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h₀ : ℕ) (hh : 1 ≤ h₀) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), hS S = h₀ → 2 ≤ Q.P.R₂ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.ϱ ≤ Q.layer.ϱb → 2 ≤ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k), 1 ≤ j → j ≤ n →
    ∀ (h : Form1 N (SequenceAverages.N0 S)) (β : ℝ), 0 < β → 320 * β ≤ 1 → (S.L : ℝ) * (10 * β) ≤ c →
      K * ((S.L : ℝ) * (10 * β)) < Real.log 2 → (∀ μ x, h μ x ∈ G.lieC) →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ β →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ β →
    ∀ y : Bp (nearT S Q n k j hj), S.ef y.val ∈ cube3 S n k →
      ∑ c, Real.exp (-(Q.P.δ / 2) *
          (nearT S Q n k j hj).dF y.val (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) c)) *
        ‖nearB Q n k j hj h 0 c‖ ≤
      8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) *
        (11 * (K * (S.L : ℝ)) * (sp S.L S.k j / sp S.L S.k (n + 1) * β)) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, hNear⟩ := near_term_near G hG hGc h₀ hh
  obtain ⟨c₂, K₂, hc₂, hK₂, hAll⟩ := nearB_bound G hG hGc h₀ hh
  refine ⟨min c₁ c₂, max K₁ K₂, lt_min hc₁ hc₂, le_max_of_le_left hK₁, ?_⟩
  intro S Q hSh hR₂2 hM hϱ hmT n hn k j hj hj1 hjn h β hβ hβ320 hLc hlog hhl hland hsup y hy
  obtain ⟨hcol, hRMT, hempty⟩ := near_seq_facts S Q hR₂2 hM hϱ hn k hj
  have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hLβ : 0 ≤ (S.L : ℝ) * β := by positivity
  have hKm : 0 ≤ max K₁ K₂ := le_max_of_le_left hK₁
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hρ0 : 0 < sp S.L S.k j / sp S.L S.k (n + 1) := div_pos hspj hspn
  have hρ1 : sp S.L S.k j / sp S.L S.k (n + 1) ≤ 1 := (div_le_one hspn).2 (sp_mono (S := S) (by omega))
  have h10 : (S.L : ℝ) * β ≤ (S.L : ℝ) * (10 * β) := by nlinarith only [hLβ, hβ, hL0]
  have h910 : (9 * β + β) = 10 * β := by ring
  -- the near bonds
  have hNear' := hNear S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h β hβ (by linarith only [hβ320])
    (h10.trans (hLc.trans (min_le_left _ _)))
    (lt_of_le_of_lt (mul_le_mul (le_max_left _ _) h10 hLβ hKm) hlog) hhl hland hsup
  -- all bonds
  have hsup0 : sp S.L S.k n * sup1On S (cube0 S n k) (0 : Form1 N (SequenceAverages.N0 S)) ≤ β := by
    have h0 : sup1On S (cube0 S n k) (0 : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
      (supOn_le_iff le_rfl).2 fun a _ => by simp
    have := Lattices.sp_pos (k := S.k) S.Lpos n
    nlinarith only [h0, this, hβ]
  obtain ⟨-, hBall, -⟩ := hAll S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h 0 β β hβ.le hβ
    (by rw [h910]; linarith only [hβ320]) (by rw [h910]; exact hLc.trans (min_le_right _ _))
    (by rw [h910]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hlog)
    (fun _ _ => (G.lieCSubmodule hG).zero_mem) hhl hland hsup0
  rw [h910] at hBall
  -- the sum
  have hδ := Q.P.δ_pos
  have hRM' : (nearT S Q n k j hj).L ≤ (nearT S Q n k j hj).R * (nearT S Q n k j hj).L ^ (nearT S Q n k j hj).mM := by
    have := hRMT; omega
  have hSum := near_r1_le Q n k hj (near_star_le Q)
  let P : LBond (nearT S Q n k j hj) → Prop := fun c =>
    c ∉ retainedLayerBonds (nearT S Q n k j hj)
        (SeqDom.ef (nearT S Q n k j hj) '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) ∨
      (1 ≤ c.scale ∧ ∀ b ∈ regionBonds (nearT S Q n k j hj) c.scale c.val.2.1 c.val.2.2,
        S.ef b.2 ∈ cube4 S n k ∧ S.ef (b.2 + unit _ b.1) ∈ cube4 S n k)
  -- a bond outside the layer bonds of `□₀` carries `0`
  have hzero : ∀ c : LBond (nearT S Q n k j hj), c ∉ retainedLayerBonds (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) →
      nearB Q n k j hj h 0 c = 0 := fun c hnl => by
    unfold nearB supportDeviation
    simp only [hnl, ite_false]
  have hA0 : 0 ≤ max K₁ K₂ * ((S.L : ℝ) * (sp S.L S.k j / sp S.L S.k (n + 1) * β)) := by positivity
  have hsum := near_far_sum (nearT S Q n k j hj) hδ hRM' hSum y P (fun c => ‖nearB Q n k j hj h 0 c‖)
    (A := max K₁ K₂ * ((S.L : ℝ) * (sp S.L S.k j / sp S.L S.k (n + 1) * β)))
    (B := max K₁ K₂ * ((S.L : ℝ) * (10 * β)))
    (D := (gridSide S (S.L ^ S.mM) n - 2 * sp S.L S.k j) / sp S.L S.k j) hA0 (by positivity)
    (fun c hc => by
      by_cases hl : c ∈ retainedLayerBonds (nearT S Q n k j hj)
          (SeqDom.ef (nearT S Q n k j hj) '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k))
      · rcases hc with hnl | ⟨hsc, hreg⟩
        · exact absurd hl hnl
        · exact (hNear' c hl hsc hreg).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · show ‖nearB Q n k j hj h 0 c‖ ≤ _
        rw [hzero c hl, norm_zero]; exact hA0)
    (fun c hc => by
      have hl : c ∈ retainedLayerBonds (nearT S Q n k j hj)
          (SeqDom.ef (nearT S Q n k j hj) '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) :=
        not_not.1 fun h' => hc (Or.inl h')
      refine ⟨(norm_le_pi_norm _ c).trans (hBall.trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))), ?_⟩
      by_cases hsc : 1 ≤ c.scale
      · exact near_far_dF Q hR₂2 hM hϱ hn k hj c (fun hreg => hc (Or.inr ⟨hsc, hreg⟩)) y.val hy
      · have hc0 : c.scale = 0 := by omega
        have h1 := near_scale_zero_far Q hM hn k hj hj1 c hc0 hy
        have h2 := near_dF_ge_dist Q hR₂2 hM hϱ hn k hj c y.val
        refine le_trans ?_ h2
        rw [div_le_div_iff_of_pos_right hspj]
        linarith only [h1, hspj])
  -- `e^{−(δ/4)D} ⩽ a_j/a_{n+1}`
  have hDe : (gridSide S (S.L ^ S.mM) n - 2 * sp S.L S.k j) / sp S.L S.k j =
      (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (n - j) - 2 := by
    have hsn : sp S.L S.k n = (S.L : ℝ) ^ (n - j) * sp S.L S.k j := by
      show (S.L : ℝ) ^ n * eta S.L S.k = (S.L : ℝ) ^ (n - j) * ((S.L : ℝ) ^ j * eta S.L S.k)
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hjn]
    unfold gridSide
    rw [hsn]
    push_cast
    field_simp
  have hρe : ((S.L : ℝ) ^ (n - j + 1))⁻¹ = sp S.L S.k j / sp S.L S.k (n + 1) := by
    show _ = (S.L : ℝ) ^ j * eta S.L S.k / ((S.L : ℝ) ^ (n + 1) * eta S.L S.k)
    have heta := (eta_pos (k := S.k) S.Lpos).ne'
    have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
    rw [show n + 1 = (n - j + 1) + j by omega]
    field_simp
    ring
  have hdec := near_decay_le Q hM (n - j)
  rw [← hDe, hρe] at hdec
  refine hsum.trans ?_
  have hc1 : 0 ≤ 8 * ((nearT S Q n k j hj).toContSeq).c1 (1 / 2) (Q.P.δ / 2) := by
    have := retained_background_bond_summation (nearT S Q n k j hj) (by positivity) hRM' hSum ∅ y
    simp only [Finset.sum_empty] at this
    nlinarith only [this, Real.exp_pos (-(Q.P.δ / 2 / 2) * retainedDirectionDistance (nearT S Q n k j hj) ∅ y.val)]
  refine mul_le_mul_of_nonneg_left ?_ hc1
  have hB0 : 0 ≤ max K₁ K₂ * ((S.L : ℝ) * (10 * β)) := by positivity
  calc max K₁ K₂ * ((S.L : ℝ) * (sp S.L S.k j / sp S.L S.k (n + 1) * β)) +
        max K₁ K₂ * ((S.L : ℝ) * (10 * β)) *
          Real.exp (-(Q.P.δ / 4) * ((gridSide S (S.L ^ S.mM) n - 2 * sp S.L S.k j) / sp S.L S.k j))
      ≤ max K₁ K₂ * ((S.L : ℝ) * (sp S.L S.k j / sp S.L S.k (n + 1) * β)) +
        max K₁ K₂ * ((S.L : ℝ) * (10 * β)) * (sp S.L S.k j / sp S.L S.k (n + 1)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hdec hB0)
    _ = 11 * (max K₁ K₂ * (S.L : ℝ)) * (sp S.L S.k j / sp S.L S.k (n + 1) * β) := by ring

/-- **`□^{∼4}` lies in the inner domain of the support theorem on `□₀`**: the cells of the side `a = M₁a₀` are at a
distance at least `(21 + 5R₁)a` from the complement of `□₀` when they meet `□^{∼4}`, since the points of `□^{∼4}` are at
a distance greater than `s = Ma_n` from it (`cube4_deep`) and `s ⩾ 54LR₂M₁a₀ ⩾ (22 + 5R₁)a` (`eq:layer-condition`,
`M ⩾ 2(27 + L)M_c`). -/
theorem cube4_subset_inner {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hR : 22 + 5 * Q.P.R₁ ≤ Q.P.R₂) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k) :
    cube4 S n k ⊆ nearΩ S Q n k j hj := by
  intro x hx
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have ha0 := a0_pos S
  set a : ℝ := (S.L : ℝ) ^ Q.P.m₁ * a0 S with ha
  have hapos : 0 < a := by positivity
  -- `s ⩾ (22 + 5R₁)a`
  have hs : (22 + 5 * (Q.P.R₁ : ℝ)) * a ≤ stepSide S n := by
    have hcond : (S.L : ℝ) * Q.layer.R₂ * Q.layer.M₁ ≤ (S.L : ℝ) ^ Q.mc := Q.isMc.1.1
    rw [Q.layer_R₂, Q.layer_M₁] at hcond
    have hM' : 2 * (27 + (S.L : ℝ)) * (S.L : ℝ) ^ Q.mc ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hM
    have hR' : (22 + 5 * (Q.P.R₁ : ℝ)) ≤ Q.P.R₂ := by exact_mod_cast hR
    have hsp : a0 S ≤ sp S.L S.k n := by
      have := sp_mono (S := S) (Nat.zero_le n)
      rwa [show sp S.L S.k 0 = a0 S by show (S.L : ℝ) ^ 0 * eta S.L S.k = eta S.L S.k; rw [pow_zero, one_mul]]
        at this
    have hm1 : (1 : ℝ) ≤ (S.L : ℝ) ^ Q.P.m₁ := one_le_pow₀ hL1
    have hR0 : (0 : ℝ) ≤ Q.P.R₁ := Nat.cast_nonneg _
    have hpow : (22 + 5 * (Q.P.R₁ : ℝ)) * (S.L : ℝ) ^ Q.P.m₁ ≤ (S.L : ℝ) ^ S.mM := by
      have h1 : (22 + 5 * (Q.P.R₁ : ℝ)) * (S.L : ℝ) ^ Q.P.m₁ ≤ (S.L : ℝ) * Q.P.R₂ * (S.L : ℝ) ^ Q.P.m₁ := by
        have : (22 + 5 * (Q.P.R₁ : ℝ)) ≤ (S.L : ℝ) * Q.P.R₂ := by
          have hR2 : (0 : ℝ) ≤ Q.P.R₂ := Nat.cast_nonneg _
          nlinarith only [hR', hL1, hR2]
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have hmc : (0 : ℝ) ≤ (S.L : ℝ) ^ Q.mc := by positivity
      nlinarith only [h1, hcond, hM', hmc, hL1]
    unfold stepSide
    calc (22 + 5 * (Q.P.R₁ : ℝ)) * a = ((22 + 5 * (Q.P.R₁ : ℝ)) * (S.L : ℝ) ^ Q.P.m₁) * a0 S := by
          rw [ha]; ring
      _ ≤ (S.L : ℝ) ^ S.mM * sp S.L S.k n :=
          mul_le_mul hpow hsp ha0.le (by positivity)
  -- the cell of `x`
  obtain ⟨c, hcL, hxc⟩ := cells_cover (p := ellT S.L S.mT) hapos x
  have hnear : ∀ z ∈ cell a c, dist z x ≤ a := fun z hz => by
    rw [dist_eq_norm]
    have h1 := mem_cell.1 hz
    have h2 := mem_cell.1 hxc
    have e : z - x = (z - c) - (x - c) := by abel
    rw [e]
    calc ‖(z - c) - (x - c)‖ ≤ ‖z - c‖ + ‖x - c‖ := norm_sub_le _ _
      _ ≤ a / 2 + a / 2 := add_le_add h1 h2
      _ = a := by ring
  have hdeep : ∀ z ∈ cell a c, ∀ w ∉ cube0 S n k, (21 + 5 * (Q.P.R₁ : ℝ)) * a ≤ dist z w := fun z hz w hw => by
    have h1 := cube4_deep S (by omega) k hx hw
    have h2 := hnear z hz
    have h3 := dist_triangle x z w
    rw [dist_comm] at h2
    linarith only [h1, h2, h3, hs]
  refine Set.mem_iUnion₂.2 ⟨c, ⟨hcL, fun z hz => ?_, hdeep⟩, hxc⟩
  by_contra hz0
  have h1 := cube4_deep S (by omega) k hx hz0
  have h2 : dist x z ≤ a := (dist_comm x z).trans_le (hnear z hz)
  have hR0 : (0 : ℝ) ≤ Q.P.R₁ := Nat.cast_nonneg _
  nlinarith only [h1, h2, hs, hapos, hR0]

/-- The inner data `ΠB = B − B_ext` of the chart (the data with the rows of the exterior band removed). -/
def nearPi {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
    {hj : j ≤ S.k} (_c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat) :
    LBond (nearT S Q n k j hj) → Mat :=
  B - retainedSupportExteriorData (S := nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
    (nearΩ S Q n k j hj) B

/-- **On the bonds of `□^{∼4}` the field of the chart is the inner solution at the inner data**: `𝓗(B) = φ(ΠB)`, the
exterior form vanishing on the bonds of the inner domain (`cube4_subset_inner`). -/
theorem nearH_eq_inner {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hR : 22 + 5 * Q.P.R₁ ≤ Q.P.R₂) {n : ℕ} (hn : n + 1 ≤ S.k)
    (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj)
    (B : LBond (nearT S Q n k j hj) → Mat) (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (hx : S.ef x ∈ cube4 S n k) (hx' : S.ef (x + unit _ μ) ∈ cube4 S n k) :
    nearH c B μ x = nearφ c (nearPi c B) μ x := by
  have hin := cube4_subset_inner Q hM hR hn k hj
  have hb : x ∈ bondsOf ((nearT S Q n k j hj).ef ⁻¹' nearΩ S Q n k j hj) μ := ⟨hin hx, hin hx'⟩
  have h0 : retainedSupportExteriorForm (S := nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearΩ S Q n k j hj) c.hΩ B μ x = 0 := by
    unfold retainedSupportExteriorForm
    split_ifs with h
    · exact absurd hb h.2
    · rfl
  change nearφ c (nearPi c B) μ x + retainedSupportExteriorForm (S := nearT S Q n k j hj)
    (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearΩ S Q n k j hj) c.hΩ B μ x = _
  rw [h0, add_zero]

/-- `‖(ΠB)(c)‖ ⩽ ‖B(c)‖`, and `ΠB` has its values in `𝔤^c` where `B` does. -/
theorem nearPi_le {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
    {hj : j ≤ S.k} (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat)
    (cb : LBond (nearT S Q n k j hj)) : ‖nearPi c B cb‖ ≤ ‖B cb‖ := by
  classical
  unfold nearPi retainedSupportExteriorData
  simp only [Pi.sub_apply]
  split_ifs
  · rw [sub_self, norm_zero]; exact norm_nonneg _
  · rw [sub_zero]

/-- `ΠB ∈ 𝔤^c`. -/
theorem nearPi_mem {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
    {hj : j ≤ S.k} (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat) (hB : ∀ d, B d ∈ G.lieC)
    (cb : LBond (nearT S Q n k j hj)) : nearPi c B cb ∈ G.lieC := by
  classical
  unfold nearPi retainedSupportExteriorData
  simp only [Pi.sub_apply]
  split_ifs
  · rw [sub_self]; exact (G.lieCSubmodule hG).zero_mem
  · rw [sub_zero]; exact hB cb

open Classical in
/-- **`a‖ℓ(x)‖ + a²‖∇ℓ(x)‖ ⩽ B₆Σ`** (`eq:near-linear-quadratic`, first part): `ℓ = Dφ(0)ΠB`, decomposed into the
directions of the single bonds, each bounded by the first line of `eq:background-derivative` at `0`, with
`e^{−δd} ⩽ e^{−(δ/2)d}` and `‖ΠB(c)‖ ⩽ ‖B(c)‖`. -/
theorem near_ell_bound {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)}
    {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat)
    (hBl : ∀ d, B d ∈ G.lieC) (y : Bp (nearT S Q n k j hj)) (x : Site (SequenceAverages.N0 S))
    (hx : bc (nearT S Q n k j hj).toDomSeq x = y.val) :
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) *
        ‖evalX x (fderiv ℂ (nearφ c) 0 (nearPi c B))‖ +
      sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2 *
        ‖gradX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (nearOne S Q n k j hj)) x (fderiv ℂ (nearφ c) 0 (nearPi c B))‖ ≤
      Q.P.B₆ * ∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖ := by
  obtain ⟨-, hAll⟩ := c.inner
  obtain ⟨a, ha⟩ : ∃ a, a = sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) := ⟨_, rfl⟩
  rw [← ha]
  have hapos : 0 < a := by rw [ha]; exact Lattices.sp_pos (k := S.k) S.Lpos _
  have h0 := hAll 0 (fun _ => (G.lieCSubmodule hG).zero_mem)
    (by rw [norm_zero]; exact mul_nonneg (zero_le_one.trans Q.P.one_le_C_d) (by
      unfold cubeEps; exact div_nonneg Q.P.aV1'_pos.le Q.P.C_d'_pos.le))
  set Dφ := fderiv ℂ (nearφ c) 0 with hDφ
  set U0 := supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
    (nearOne S Q n k j hj) with hU0
  -- the single directions
  let v : LBond (nearT S Q n k j hj) → (LBond (nearT S Q n k j hj) → Mat) := fun cb =>
    Pi.single cb (nearPi c B cb)
  have hdec : nearPi c B = ∑ cb, v cb := (Finset.univ_sum_single _).symm
  have hterm : ∀ cb, a * ‖evalX x (Dφ (v cb))‖ + a ^ 2 * ‖gradX (aC S) U0 x (Dφ (v cb))‖ ≤
      Q.P.B₆ * (Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖) := fun cb => by
    have hvl : ∀ d, v cb d ∈ G.lieC := fun d => by
      by_cases hd : d = cb
      · subst hd; simp only [v, Pi.single_eq_same]; exact nearPi_mem c B hBl _
      · simp only [v, Pi.single_eq_of_ne hd]; exact (G.lieCSubmodule hG).zero_mem
    have hvs : ∀ d ≠ cb, v cb d = 0 := fun d hd => by simp only [v, Pi.single_eq_of_ne hd]
    have hb := ((h0.2.2.2.2 cb (v cb) hvl hvs y).1 x hx).1
    rw [ha]
    have hnv : ‖v cb‖ ≤ ‖B cb‖ := by
      simp only [v, Pi.norm_single]; exact nearPi_le c B cb
    have hd0 := (nearT S Q n k j hj).dF_nonneg y.val (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)
    have hexp : Real.exp (-Q.P.δ * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 cb.val.2.1)) ≤
        Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
          (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) := by
      rw [Real.exp_le_exp]
      have hδ := Q.P.δ_pos
      change -Q.P.δ * (nearT S Q n k j hj).dF y.val (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)
        ≤ _
      nlinarith only [hd0, hδ]
    refine hb.trans ?_
    have hB6 := Q.P.B₆_nonneg
    calc Q.P.B₆ * Real.exp (-Q.P.δ * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 cb.val.2.1)) *
          ‖v cb‖ ≤ Q.P.B₆ * Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
            (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hB6) hnv (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hD : Dφ (nearPi c B) = ∑ cb, Dφ (v cb) := by rw [hdec, map_sum]
  have hs1 : ‖evalX x (Dφ (nearPi c B))‖ ≤ ∑ cb, ‖evalX x (Dφ (v cb))‖ :=
    (le_of_eq (congrArg norm ((congrArg (evalX x) hD).trans (map_sum (evalX x) _ _)))).trans (norm_sum_le _ _)
  have hs2 : ‖gradX (aC S) U0 x (Dφ (nearPi c B))‖ ≤ ∑ cb, ‖gradX (aC S) U0 x (Dφ (v cb))‖ :=
    (le_of_eq (congrArg norm ((congrArg (gradX (aC S) U0 x) hD).trans (map_sum (gradX (aC S) U0 x) _ _)))).trans
      (norm_sum_le _ _)
  rw [Finset.mul_sum]
  calc a * ‖evalX x (Dφ (nearPi c B))‖ + a ^ 2 * ‖gradX (aC S) U0 x (Dφ (nearPi c B))‖
      ≤ a * ∑ cb, ‖evalX x (Dφ (v cb))‖ + a ^ 2 * ∑ cb, ‖gradX (aC S) U0 x (Dφ (v cb))‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hs1 hapos.le)
          (mul_le_mul_of_nonneg_left hs2 (by positivity))
    _ = ∑ cb, (a * ‖evalX x (Dφ (v cb))‖ + a ^ 2 * ‖gradX (aC S) U0 x (Dφ (v cb))‖) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    _ ≤ _ := Finset.sum_le_sum fun cb _ => hterm cb

open Classical in
/-- **The second derivative along `ΠB` by the double sum**: for `B' ∈ 𝔤^c` with `‖B'‖ < C_dε` and `R = C_dε − ‖B'‖`,
`a‖D²φ(B')[ΠB, ΠB](x)‖ ⩽ (B₆/R)Σ²` and `a²‖∇D²φ(B')[ΠB, ΠB](x)‖ ⩽ (B₆/R)Σ²`, `Σ = Σ_c e^{−(δ/2)d(y,c)}‖B(c)‖`
(the bilinear expansion over the single-bond directions and `near_second_deriv_sym`). -/
theorem near_second_sum {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)}
    {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj) (B B₁ : LBond (nearT S Q n k j hj) → Mat)
    (hBl : ∀ d, B d ∈ G.lieC) (hB₁l : ∀ d, B₁ d ∈ G.lieC) (hR : ‖B₁‖ < Q.P.C_d * cubeEps S Q)
    (y : Bp (nearT S Q n k j hj)) (x : Site (SequenceAverages.N0 S))
    (hx : bc (nearT S Q n k j hj).toDomSeq x = y.val) :
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) *
        ‖evalX x (fderiv ℂ (fderiv ℂ (nearφ c)) B₁ (nearPi c B) (nearPi c B))‖ ≤
      Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖) ^ 2 ∧
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2 *
        ‖gradX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (nearOne S Q n k j hj)) x (fderiv ℂ (fderiv ℂ (nearφ c)) B₁ (nearPi c B) (nearPi c B))‖ ≤
      Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖) ^ 2 := by
  have hR0 : 0 < Q.P.C_d * cubeEps S Q - ‖B₁‖ := by linarith only [hR]
  have hM0 : 0 ≤ Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) := div_nonneg Q.P.B₆_nonneg hR0.le
  obtain ⟨a, ha⟩ : ∃ a, a = sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) := ⟨_, rfl⟩
  rw [← ha]
  have hapos : 0 < a := by rw [ha]; exact Lattices.sp_pos (k := S.k) S.Lpos _
  set D2 := fderiv ℂ (fderiv ℂ (nearφ c)) B₁ with hD2
  set U0 := supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
    (nearOne S Q n k j hj) with hU0
  let v : LBond (nearT S Q n k j hj) → (LBond (nearT S Q n k j hj) → Mat) := fun cb =>
    Pi.single cb (nearPi c B cb)
  let w : LBond (nearT S Q n k j hj) → ℝ := fun cb => Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
    (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖
  have hdec : nearPi c B = ∑ cb, v cb := (Finset.univ_sum_single _).symm
  have hvl : ∀ cb d, v cb d ∈ G.lieC := fun cb d => by
    by_cases hd : d = cb
    · subst hd; simp only [v, Pi.single_eq_same]; exact nearPi_mem c B hBl _
    · simp only [v, Pi.single_eq_of_ne hd]; exact (G.lieCSubmodule hG).zero_mem
  have hvs : ∀ cb, ∀ d ≠ cb, v cb d = 0 := fun cb d hd => by simp only [v, Pi.single_eq_of_ne hd]
  -- each pair of directions
  have hpair : ∀ c₁ c₂, a * ‖evalX x (D2 (v c₁) (v c₂))‖ ≤
      Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (w c₁ * w c₂) ∧
      a ^ 2 * ‖gradX (aC S) U0 x (D2 (v c₁) (v c₂))‖ ≤
      Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (w c₁ * w c₂) := fun c₁ c₂ => by
    have h := near_second_deriv_sym c B₁ (v c₁) (v c₂) hB₁l (hvl c₁) (hvl c₂) c₁ c₂ (hvs c₁) (hvs c₂) hR y x hx
    rw [← ha] at h
    have hn1 : ‖v c₁‖ ≤ ‖B c₁‖ := by simp only [v, Pi.norm_single]; exact nearPi_le c B c₁
    have hn2 : ‖v c₂‖ ≤ ‖B c₂‖ := by simp only [v, Pi.norm_single]; exact nearPi_le c B c₂
    set E₁ := Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
      (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) c₁)) with hE₁
    set E₂ := Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
      (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) c₂)) with hE₂
    have he : Real.exp (-Q.P.δ * (((nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₁.val.2.1) +
        (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₂.val.2.1)) / 2)) = E₁ * E₂ := by
      rw [hE₁, hE₂, ← Real.exp_add]; congr 1
      change _ = -(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₁.val.2.1) +
        -(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val (crd (nearT S Q n k j hj) 0 c₂.val.2.1)
      ring
    have e1 : 0 ≤ E₁ := (Real.exp_pos _).le
    have e2 : 0 ≤ E₂ := (Real.exp_pos _).le
    have hbound : Q.P.B₆ * ‖v c₁‖ * ‖v c₂‖ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (E₁ * E₂) ≤
        Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (w c₁ * w c₂) := by
      have hv1 := norm_nonneg (v c₁)
      have hv2 := norm_nonneg (v c₂)
      calc Q.P.B₆ * ‖v c₁‖ * ‖v c₂‖ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (E₁ * E₂)
          = Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * ((E₁ * ‖v c₁‖) * (E₂ * ‖v c₂‖)) := by ring
        _ ≤ Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * ((E₁ * ‖B c₁‖) * (E₂ * ‖B c₂‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hn1 e1)
              (mul_le_mul_of_nonneg_left hn2 e2) (by positivity) (by positivity)) hM0
        _ = _ := rfl
    rw [he] at h
    exact ⟨h.1.trans hbound, h.2.trans hbound⟩
  -- the double sum
  have hD : D2 (nearPi c B) (nearPi c B) = ∑ c₁, ∑ c₂, D2 (v c₁) (v c₂) := by
    rw [hdec]
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_comm
  have hsq : (∑ cb, w cb) ^ 2 = ∑ c₁, ∑ c₂, w c₁ * w c₂ := by
    rw [sq, Finset.sum_mul_sum]
  have hs1 : ‖evalX x (D2 (nearPi c B) (nearPi c B))‖ ≤ ∑ c₁, ∑ c₂, ‖evalX x (D2 (v c₁) (v c₂))‖ := by
    rw [hD, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c₁ _ => ?_)
    rw [map_sum]
    exact norm_sum_le _ _
  have hs2 : ‖gradX (aC S) U0 x (D2 (nearPi c B) (nearPi c B))‖ ≤
      ∑ c₁, ∑ c₂, ‖gradX (aC S) U0 x (D2 (v c₁) (v c₂))‖ := by
    refine (le_of_eq (congrArg norm ((congrArg (gradX (aC S) U0 x) hD).trans
      (map_sum (gradX (aC S) U0 x) _ _)))).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c₁ _ => ?_))
    exact (le_of_eq (congrArg norm (map_sum (gradX (aC S) U0 x) _ _))).trans (norm_sum_le _ _)
  constructor
  · calc a * ‖evalX x (D2 (nearPi c B) (nearPi c B))‖ ≤ a * ∑ c₁, ∑ c₂, ‖evalX x (D2 (v c₁) (v c₂))‖ :=
          mul_le_mul_of_nonneg_left hs1 hapos.le
      _ = ∑ c₁, ∑ c₂, a * ‖evalX x (D2 (v c₁) (v c₂))‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ ≤ ∑ c₁, ∑ c₂, Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (w c₁ * w c₂) :=
          Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ => (hpair c₁ c₂).1
      _ = _ := by rw [hsq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  · calc a ^ 2 * ‖gradX (aC S) U0 x (D2 (nearPi c B) (nearPi c B))‖ ≤
          a ^ 2 * ∑ c₁, ∑ c₂, ‖gradX (aC S) U0 x (D2 (v c₁) (v c₂))‖ :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = ∑ c₁, ∑ c₂, a ^ 2 * ‖gradX (aC S) U0 x (D2 (v c₁) (v c₂))‖ := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ ≤ ∑ c₁, ∑ c₂, Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B₁‖) * (w c₁ * w c₂) :=
          Finset.sum_le_sum fun c₁ _ => Finset.sum_le_sum fun c₂ _ => (hpair c₁ c₂).2
      _ = _ := by rw [hsq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm

/-- `‖ΠB‖ ⩽ ‖B‖`. -/
theorem norm_nearPi_le {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)}
    {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat) :
    ‖nearPi c B‖ ≤ ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun cb => (nearPi_le c B cb).trans (norm_le_pi_norm B cb)

open Classical in
/-- **The remainder `𝐫_τ = φ(τΠB) − τDφ(0)ΠB`** (`eq:near-linear-quadratic`, second part): for `B ∈ 𝔤^c` with
`‖B‖ < C_dε` and `τ ∈ [0, 1]`, `a‖𝐫_τ(x)‖` and `a²‖∇𝐫_τ(x)‖` are at most `(B₆/(C_dε − ‖B‖))Σ²τ²`
(`first_order_remainder` with the bound `near_second_sum` along the segment `sΠB`, `‖sΠB‖ ⩽ ‖B‖`). -/
theorem near_remainder_bound {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (c : NearChart S Q n k j hj)
    (B : LBond (nearT S Q n k j hj) → Mat) (hBl : ∀ d, B d ∈ G.lieC) (hR : ‖B‖ < Q.P.C_d * cubeEps S Q)
    (y : Bp (nearT S Q n k j hj)) (x : Site (SequenceAverages.N0 S))
    (hx : bc (nearT S Q n k j hj).toDomSeq x = y.val) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) *
        ‖evalX x (nearφ c ((τ : ℂ) • nearPi c B) - (τ : ℂ) • fderiv ℂ (nearφ c) 0 (nearPi c B))‖ ≤
      Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * (∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖) ^ 2 * τ ^ 2 ∧
    sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2 *
        ‖gradX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (nearOne S Q n k j hj)) x
          (nearφ c ((τ : ℂ) • nearPi c B) - (τ : ℂ) • fderiv ℂ (nearφ c) 0 (nearPi c B))‖ ≤
      Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * (∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
        (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖) ^ 2 * τ ^ 2 := by
  obtain ⟨hφ0, hAll⟩ := c.inner
  have hapos := Lattices.sp_pos (k := S.k) S.Lpos ((nearT S Q n k j hj).toDomSeq.sc y.val)
  have hPil : ∀ d, nearPi c B d ∈ G.lieC := nearPi_mem c B hBl
  have hPin := norm_nearPi_le c B
  -- the segment `sΠB`, `s ∈ [0, 1]`
  have hseg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (∀ d, ((s : ℂ) • nearPi c B) d ∈ G.lieC) ∧
      ‖(s : ℂ) • nearPi c B‖ ≤ ‖B‖ := fun s hs0 hs1 => by
    refine ⟨fun d => (G.lieCSubmodule hG).smul_mem _ (hPil d), ?_⟩
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
    calc s * ‖nearPi c B‖ ≤ 1 * ‖B‖ := mul_le_mul hs1 hPin (norm_nonneg _) zero_le_one
      _ = ‖B‖ := one_mul _
  have hφ : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → AnalyticAt ℂ (nearφ c) ((s : ℂ) • nearPi c B) := fun s hs0 hs1 =>
    (hAll _ (hseg s hs0 hs1).1 ((hseg s hs0 hs1).2.trans hR.le)).1
  have hR0 : 0 < Q.P.C_d * cubeEps S Q - ‖B‖ := by linarith only [hR]
  -- the second derivative along the segment
  have hD2 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) *
          ‖evalX x (fderiv ℂ (fderiv ℂ (nearφ c)) ((s : ℂ) • nearPi c B) (nearPi c B) (nearPi c B))‖ ≤
        Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * (∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
          (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖) ^ 2 ∧
      sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2 *
          ‖gradX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
            (nearOne S Q n k j hj)) x
            (fderiv ℂ (fderiv ℂ (nearφ c)) ((s : ℂ) • nearPi c B) (nearPi c B) (nearPi c B))‖ ≤
        Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * (∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
          (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖) ^ 2 := fun s hs0 hs1 => by
    have hsR := (hseg s hs0 hs1).2
    have h := near_second_sum c B ((s : ℂ) • nearPi c B) hBl (hseg s hs0 hs1).1 (lt_of_le_of_lt hsR hR) y x hx
    have hmono : Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖(s : ℂ) • nearPi c B‖) ≤
        Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) :=
      div_le_div_of_nonneg_left Q.P.B₆_nonneg hR0 (by linarith only [hsR])
    have hSig := sq_nonneg (∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
      (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖)
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right hmono hSig), h.2.trans (mul_le_mul_of_nonneg_right hmono hSig)⟩
  constructor
  · have h := NearCauchy.first_order_remainder (nearφ c) (nearPi c B) hφ hφ0 (evalX x)
      (M := Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * (∑ cb, Real.exp (-(Q.P.δ / 2) *
        (nearT S Q n k j hj).dF y.val (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) *
          ‖B cb‖) ^ 2 / sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val))
      (fun s hs0 hs1 => by rw [le_div_iff₀ hapos, mul_comm]; exact (hD2 s hs0 hs1).1) hτ0 hτ1
    rw [map_sub, map_smul]
    calc _ ≤ sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) * (Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) *
          (∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
            (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖) ^ 2 /
              sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) * τ ^ 2) :=
          mul_le_mul_of_nonneg_left h hapos.le
      _ = _ := by field_simp
  · have h := NearCauchy.first_order_remainder (nearφ c) (nearPi c B) hφ hφ0
      (gradX (aC S) (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (nearOne S Q n k j hj)) x)
      (M := Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) * (∑ cb, Real.exp (-(Q.P.δ / 2) *
        (nearT S Q n k j hj).dF y.val (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) *
          ‖B cb‖) ^ 2 / sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2)
      (fun s hs0 hs1 => by rw [le_div_iff₀ (by positivity), mul_comm]; exact (hD2 s hs0 hs1).2) hτ0 hτ1
    erw [map_sub, map_smul]
    calc _ ≤ sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2 * (Q.P.B₆ / (Q.P.C_d * cubeEps S Q - ‖B‖) *
          (∑ cb, Real.exp (-(Q.P.δ / 2) * (nearT S Q n k j hj).dF y.val
            (BlockFormDirichlet.LayerBump.initialFine (nearT S Q n k j hj) cb)) * ‖B cb‖) ^ 2 /
              sp S.L S.k ((nearT S Q n k j hj).toDomSeq.sc y.val) ^ 2 * τ ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by field_simp

end RetainedSmallField
end CoreLean

end
