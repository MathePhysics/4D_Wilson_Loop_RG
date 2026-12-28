module

public import CoreLean.PolarisationChart
public import CoreLean.ZoneIso
public import CoreLean.NearDerivatives
public import CoreLean.NearDataPoint

@[expose] public section

/-! # The cone conditions of the isometries at the configurations of the polarisation

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(ii): the transport of the averages of
`U_j(e^{iB})` under an isometry `r` (`lem:average`(iv) for the averages of all orders). The transports of the averaging
operators hold at a configuration on the cones of the bonds of the layers and of the determining points
(`ConeIso`, `ConeIsoP`, `thm:unit-lattice`(iv)(b)); they hold at `e^{ia₀A}U` for a regular `U` and a small covariant
field `A` (`coneIso_of_wide_regular`, `coneIsoP_of_wide_regular`).

The configuration of the polarisation at the data `B` is `e^{ia₀𝓗(B)}` (`zoneE`, the trivial background,
`zoneOne_value`). The trivial configuration is regular with the constant `0` (`regWide_oneC`), and the field
`a₀𝓗(B)` is covariant with the constant `xNorm(𝓗(B))` on the whole torus (`regCov_zoneH`: `L^i a₀ = a_i ⩽ a_j` and
`(L^i)²a₀² = a_i² ⩽ a_j²` at the levels `i ⩽ j` of the domains, `norm_le_sup1On`, `step_le_supGrad`), which is at most a
constant times `‖B‖` (`prop:near-derivatives`(vi) with `X' = 𝕋`). So for `B` small the cone conditions hold at
`zoneE(B)`, for every signed permutation and every choice of the translations of the levels (`zone_cone_iso`), with
a radius `min{C_dε_*, ε₀}` whose number `ε₀` depends on `L`, `G`, `P₀` only (`zone_cone_iso_unif`).
* `truncD_univ`, `regWide_oneC`, `regCov_zoneH`, `zone_cone_iso_unif`, `zone_cone_iso`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge MultiscaleAverages SFBounds WalkLocal PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
theorem truncD_univ (T : SeqDom) (X : Form1 N (SequenceAverages.N0 T)) :
    truncD T (T.ef ⁻¹' univ) X = X := by
  funext μ x
  unfold truncD
  have hx : x ∈ nearD T (T.ef ⁻¹' univ) := mem_nearD_of_mem (mem_univ (T.ef x))
  simp only [hx, ↓reduceIte]

omit [NeZero N] in
/-- **The trivial configuration is regular with the constant `0` on the wide class.** -/
theorem regWide_oneC (T : SeqDom) (m : ℕ) (R : Set (Site (SequenceAverages.N0 T))) :
    T.toDomSeq.RegWide G m (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) 0 R := by
  intro j _ c s _ _
  refine ⟨fun _ => 1, fun _ _ => 0, fun _ _ => G.carrier.one_mem, fun μ z _ _ => ⟨G.zero_mem_lie, ?_, ?_⟩,
    fun μ ν z _ _ _ _ => ?_, fun h => absurd h (by simp)⟩
  · simp [RelativeAverage.oneC]
  · simp
  · simp

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- `L^ia₀ ⩽ a_j` at the levels `i ⩽ j`. -/
lemma pow_a0_le {i : ℕ} (hi : i ≤ j) : (S.L : ℝ) ^ i * a0 S ≤ sp S.L S.k j := by
  unfold sp
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL hi) (a0_pos S).le

/-- **The field of the polarisation is covariant on the torus with the constant of its norm `xNormF`.** -/
theorem regCov_zoneH (β : ℝ) (H : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))) :
    RegCovFieldOn (zoneT S Q univ j hj) (nearD (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ))
      (RelativeAverage.oneC : Config N (SequenceAverages.N0 (zoneT S Q univ j hj)))
      (aC (zoneT S Q univ j hj) • H) (xNormF S univ j β H) := by
  have hle : ∀ i, (zoneT S Q univ j hj).Ω i ≠ ∅ → i ≤ j := fun i h => by
    by_contra hi; exact h (zone_Ω_gt S Q hj i (not_le.1 hi))
  have hsp0 : 0 ≤ sp S.L S.k j := (Lattices.sp_pos (k := S.k) S.Lpos j).le
  have hsup : sp S.L S.k j * sup1On S univ H ≤ xNormF S univ j β H :=
    le_max_of_le_left (le_max_left _ _)
  have hgrad : sp S.L S.k j ^ 2 * supGradOn S univ (fun _ _ => 1) H ≤ xNormF S univ j β H :=
    le_max_of_le_left (le_max_right _ _)
  constructor
  · intro i μ x _ hx _
    have hi := hle i (Set.nonempty_iff_ne_empty.1 ⟨_, hx⟩)
    have h1 : ‖H μ x‖ ≤ sup1On S univ H := norm_le_sup1On S H (X := univ) ⟨mem_univ _, mem_univ _⟩
    have h2 := pow_a0_le S hi
    show (S.L : ℝ) ^ i * ‖aC S • H μ x‖ ≤ _
    rw [norm_aC_smul, ← mul_assoc]
    calc (S.L : ℝ) ^ i * a0 S * ‖H μ x‖ ≤ sp S.L S.k j * sup1On S univ H :=
          mul_le_mul h2 h1 (norm_nonneg _) hsp0
      _ ≤ _ := hsup
  · intro i μ ν x _ _ hx _ _ _
    have hi := hle i (Set.nonempty_iff_ne_empty.1 ⟨_, hx⟩)
    have h1 : ‖H ν (x + unit _ μ) - H ν x‖ ≤ a0 S * supGradOn S univ (fun _ _ => 1) H :=
      step_le_supGrad S H (X := univ) ⟨mem_univ _, mem_univ _, mem_univ _, mem_univ _⟩
    have h2 := pow_a0_le S hi
    have hg0 : 0 ≤ supGradOn S univ (fun _ _ => 1) H := supOn_nonneg fun _ => norm_nonneg _
    show ((S.L : ℝ) ^ i) ^ 2 * ‖Ad (RelativeAverage.oneC μ x) (aC S • H ν (x + unit _ μ)) - aC S • H ν x‖ ≤ _
    rw [show RelativeAverage.oneC μ x = (1 : Matˣ) from rfl, Ad_one, ← smul_sub, norm_aC_smul]
    calc ((S.L : ℝ) ^ i) ^ 2 * (a0 S * ‖H ν (x + unit _ μ) - H ν x‖)
        ≤ ((S.L : ℝ) ^ i) ^ 2 * (a0 S * (a0 S * supGradOn S univ (fun _ _ => 1) H)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (a0_pos S).le) (by positivity)
      _ = ((S.L : ℝ) ^ i * a0 S) ^ 2 * supGradOn S univ (fun _ _ => 1) H := by ring
      _ ≤ sp S.L S.k j ^ 2 * supGradOn S univ (fun _ _ => 1) H :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by have := a0_pos S; positivity) h2 2) hg0
      _ ≤ _ := hgrad

variable {S Q} in
theorem zoneE_eq_moveC (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → Mat) :
    (zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q univ j hj))) =
      AverageHolo.moveC RelativeAverage.oneC (aC (zoneT S Q univ j hj) • zoneH c B) := by
  unfold zoneE
  rw [zoneOne_value]
  rfl

/-- **The cone conditions of the isometries at the configurations of the polarisation, for small data**, with the
radius `min{C_dε_*, ε₀}`, `ε₀ = min{a, a_P}/(2K)` chosen before the setting and the chart (`a`, `a_P` of
`coneIso_of_wide_regular`, `coneIsoP_of_wide_regular`, `K = |C_{H0}| + 1`, numbers of `L`, `G`, `P₀`). -/
theorem zone_cone_iso_unif (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hj : j ≤ S.k) (c : ZoneChart S Q univ j hj),
    ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < min (Q.P.C_d * cubeEps S Q) ε₀ →
      ∀ (P : SignedPerm) (tr : ∀ l, Site (nn (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT
        (zoneT S Q univ j hj).k l)),
      (∀ b : LBond (zoneT S Q univ j hj), P.ConeIso (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT
        (zoneT S Q univ j hj).k (zoneE (S := S) c (dataL hG _ B)) tr b.scale b.1.2.2
          (crd (zoneT S Q univ j hj) b.scale b.1.2.1)) ∧
      (∀ y ∈ SmallFieldBlocks.detB (zoneT S Q univ j hj).toDomSeq, P.ConeIsoP (hS (zoneT S Q univ j hj))
        (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (zoneE (S := S) c (dataL hG _ B)) tr
          ((zoneT S Q univ j hj).toDomSeq.sc y)
          (crd (zoneT S Q univ j hj) ((zoneT S Q univ j hj).toDomSeq.sc y) ((zoneT S Q univ j hj).ef y))) := by
  classical
  obtain ⟨a, ha, hQa⟩ := BlockFormDirichlet.LayerBump.coneIso_of_wide_regular G hGc R₀.L R₀.three_le_L
  obtain ⟨aP, haP, hWa⟩ := WalkLocal.coneIsoP_of_wide_regular G hGc hconn R₀.L R₀.three_le_L
  obtain ⟨a₆, c₁₅, c₂₀, C₂₀, -, -, -, -, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min a aP / (2 * (|nearCH0 R₀.L P₀| + 1)), by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd j hj1 hj c
  set T := zoneT S Q univ j hj with hT
  obtain ⟨-, hvi, -⟩ := hND S Q hSL hSame hϱ hM hβd (n := j) (j := j) hj hj1 le_rfl (Z := univ)
    (isCubeUnion_univ S S.mM (j - 1)) c
  -- the constants of the sequence
  obtain ⟨hm₁2, h21, hR₂, -, -, -, -⟩ := hP₀
  obtain ⟨e_m₁, -, e_R₂, -⟩ := hSame
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [e_R₂]; exact (by norm_num : 2 ≤ 6).trans ((Nat.le_add_left 6 _).trans hR₂)
  obtain ⟨-, -, -, -, -, hR27⟩ := pairSetting_geometry Q hR₂2 hM hϱ
  have hT21 : 21 * T.L ≤ T.R := by
    show 21 * S.L ≤ 27 * S.L ^ (Q.mc - Q.P.m₁)
    rw [e_R₂] at hR27
    have h1 : P₀.R₁ ≤ R₀.L * (20 + 5 * P₀.R₁) :=
      le_trans (by omega : P₀.R₁ ≤ 20 + 5 * P₀.R₁) (Nat.le_mul_of_pos_left _ R₀.Lpos)
    have h2 : 21 * S.L = 21 * R₀.L := by rw [hSL]
    omega
  have hTm : 2 ≤ T.mM := by show 2 ≤ Q.P.m₁; rw [e_m₁]; exact hm₁2
  have hTL : T.L = R₀.L := hSL
  -- the radius
  set K : ℝ := |nearCH0 R₀.L P₀| + 1 with hK
  have hK0 : 0 < K := by positivity
  have hCd : 0 < Q.P.C_d * cubeEps S Q :=
    mul_pos (lt_of_lt_of_le one_pos Q.P.one_le_C_d) (div_pos Q.P.aV1'_pos Q.P.C_d'_pos)
  intro B hB P tr
  have hB1 : ‖B‖ < Q.P.C_d * cubeEps S Q := hB.trans_le (min_le_left _ _)
  have hB2 : ‖B‖ < min a aP / (2 * K) := hB.trans_le (min_le_right _ _)
  -- the norm of the field
  have hx := hvi (X' := univ) (fun _ _ w hw => absurd (mem_univ w) hw) B hB1
  set H := zoneH c (dataL hG T B) with hH
  have hxF : xNormF S univ j Q.βd H ≤ min a aP := by
    have e : xNorm hG univ j Q.βd (zoneHK c B) = xNormF S univ j Q.βd H := by
      unfold xNorm; rw [zoneHK_lift c hB1]
    rw [← e]
    refine hx.trans ?_
    have hr := norm_restrictBonds_le (nearBonds T univ (gridSide S (S.L ^ S.mM) j / 2)) B
    have hexp : Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) j / 2 / sp S.L S.k j)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        have hδ := P₀.δ_pos
        have := gridSide_pos S S.mM j
        have := Lattices.sp_pos (k := S.k) S.Lpos j
        have h0 : 0 ≤ gridSide S (S.L ^ S.mM) j / 2 / sp S.L S.k j := by positivity
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith only [hδ]) h0)
    have hsum : ‖restrictBonds (nearBonds T univ (gridSide S (S.L ^ S.mM) j / 2)) B‖ +
        Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) j / 2 / sp S.L S.k j)) * ‖B‖ ≤ 2 * ‖B‖ := by
      have := mul_le_mul_of_nonneg_right hexp (norm_nonneg B)
      linarith
    have hs0 : 0 ≤ ‖restrictBonds (nearBonds T univ (gridSide S (S.L ^ S.mM) j / 2)) B‖ +
        Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) j / 2 / sp S.L S.k j)) * ‖B‖ := by positivity
    calc nearCH0 R₀.L P₀ * (‖restrictBonds (nearBonds T univ (gridSide S (S.L ^ S.mM) j / 2)) B‖ +
          Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) j / 2 / sp S.L S.k j)) * ‖B‖)
        ≤ K * (2 * ‖B‖) :=
          mul_le_mul (by rw [hK]; linarith [le_abs_self (nearCH0 R₀.L P₀)]) hsum hs0 hK0.le
      _ ≤ K * (2 * (min a aP / (2 * K))) := mul_le_mul_of_nonneg_left (by linarith) hK0.le
      _ = min a aP := by field_simp
  have hcov := regCov_zoneH S Q hj Q.βd H
  have hα₁ : 0 ≤ xNormF S univ j Q.βd H := xNormF_nonneg S univ j Q.βd H
  have hz := zoneE_eq_moveC hj c (dataL hG T B)
  have hWide : WideDom T (T.ef ⁻¹' univ) := fun _ _ _ _ => mem_univ _
  have hG1 : LatticeKappa.IsGField G (RelativeAverage.oneC : Config N (SequenceAverages.N0 T)) :=
    fun _ _ => G.carrier.one_mem
  have hmemA : ∀ μ x, x ∈ nearD T (T.ef ⁻¹' univ) → (aC T • H) μ x ∈ G.lieC := fun μ x _ => by
    rw [hH, ← zoneHK_lift c hB1]
    exact (G.lieCSubmodule hG).smul_mem _ (zoneHK c B μ x).2
  constructor
  · intro b
    have h := hQa T hTL hT21 (hn_of_mM T hTm) hWide RelativeAverage.oneC 0 le_rfl hG1 (regWide_oneC T _ _)
      (aC T • H) _ hα₁ hcov (by rw [mul_zero, zero_add]; exact hxF.trans (min_le_left _ _)) b P tr
    rw [truncD_univ, ← hz] at h
    exact h
  · intro y hy
    have h := hWa T hTL hT21 (hn_of_mM T hTm) hWide RelativeAverage.oneC 0 le_rfl hG1 (regWide_oneC T _ _)
      (aC T • H) hmemA _ hα₁ hcov (by rw [mul_zero, zero_add]; exact hxF.trans (min_le_right _ _)) y hy P tr
    rw [truncD_univ, ← hz] at h
    exact h


/-- **The cone conditions of the isometries at the configurations of the polarisation, for small data.** -/
theorem zone_cone_iso (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ S.k)
    (c : ZoneChart S Q univ j hj) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG, ‖B‖ < ε →
      ∀ (P : SignedPerm) (tr : ∀ l, Site (nn (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT
        (zoneT S Q univ j hj).k l)),
      (∀ b : LBond (zoneT S Q univ j hj), P.ConeIso (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT
        (zoneT S Q univ j hj).k (zoneE (S := S) c (dataL hG _ B)) tr b.scale b.1.2.2
          (crd (zoneT S Q univ j hj) b.scale b.1.2.1)) ∧
      (∀ y ∈ SmallFieldBlocks.detB (zoneT S Q univ j hj).toDomSeq, P.ConeIsoP (hS (zoneT S Q univ j hj))
        (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k (zoneE (S := S) c (dataL hG _ B)) tr
          ((zoneT S Q univ j hj).toDomSeq.sc y)
          (crd (zoneT S Q univ j hj) ((zoneT S Q univ j hj).toDomSeq.sc y) ((zoneT S Q univ j hj).ef y))) := by
  obtain ⟨ε₀, hε₀, h⟩ := zone_cone_iso_unif G hG hGc hconn R₀ P₀ hP₀
  have hCd : 0 < Q.P.C_d * cubeEps S Q :=
    mul_pos (lt_of_lt_of_le one_pos Q.P.one_le_C_d) (div_pos Q.P.aV1'_pos Q.P.C_d'_pos)
  exact ⟨min (Q.P.C_d * cubeEps S Q) ε₀, lt_min hCd hε₀, h S Q hSL hSame hϱ hM hβd hj1 hj c⟩

end RetainedSmallField
end CoreLean

end
