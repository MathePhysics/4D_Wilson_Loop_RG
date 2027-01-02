module

public import CoreLean.WilsonLoop.Core.StepWorldGround

@[expose] public section

/-!
# The Constants of the Action

`GroundStage.exists_actionStage`: for the constants of `L` and `G` there is a rate `κ₁` such that for every `κ ≥ κ₁` and every large block size `L^e` the constants of the action exist, with those of a region.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm
open WalkFamilies.ActStep GridMaps

variable {N : ℕ} [NeZero N]

/-- The constant `C₁₉` of the operators can be taken positive. -/
theorem StepObjsAt.exists_pos {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {rM : ℝ} {F : WalkNums} {mw mM : ℕ} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    (h : StepObjsAt hG R₀ P₀ rM F mw mM γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (h0 : 0 ≤ C₁₉) : ∃ C : ℝ, 0 < C ∧ StepObjsAt hG R₀ P₀ rM F mw mM γ B κp c₁₂ C a₃ a₅ αb C₁₇ := by
  obtain rfl | h1 := h0.eq_or_lt
  · refine ⟨1, one_pos, fun S n a1 a2 a3 a4 a5 a6 a7 a8 ΩD _ b1 Q b2 b3 b4 b5 W b6 b7 U b8 b9 b10 b11 => ?_⟩
    obtain ⟨O⟩ := h S n a1 a2 a3 a4 a5 a6 a7 a8 ΩD b1 Q b2 b3 b4 b5 W b6 b7 U b8 b9 b10 b11
    exact absurd O.C₁₉_pos (lt_irrefl _)
  · exact ⟨C₁₉, h1, h⟩

/-- **The constants of the action exist**: for the constants of `L` and `G`, every large rate `κ`, and every large block size `L^e`. The rate comes first, then the bound `γ_F` of the couplings of the activities, then the
block size, for which the radii `ᾱ₀, ᾱ₁` are small, and last the bound `c_s` of the data. The numbers of the minimiser and the exponent of `M_c` are those of the first stage, which do not depend on `κ` and `e`. -/
theorem GroundStage.exists_actionStage {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {hG : G.LieInput} {conn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)} {simple : G.IsSimple}
    {R₀ : SeqDom} {L49 : 49 ≤ R₀.L} (W : GroundStage hG conn simple R₀ L49) :
    ∃ κ₁ : ℝ, ∀ κ : ℝ, κ₁ ≤ κ → ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∃ S : ActionStage G R₀.L κ e, (S.K.IsSame W.K ∧ S.eMc = W.eMc ∧ S.Cgau = W.Cgau ∧ S.Kroot = W.Kroot) ∧ Nonempty (RegionAction S) := by
  have hLh : R₀.L = 2 * hS R₀ + 1 := SequenceAverages.L_eq (S := R₀)
  have hL2 : 1 < R₀.L := by omega
  have hL1 : (1 : ℝ) < R₀.L := by exact_mod_cast hL2
  have hL0 : (0 : ℝ) < R₀.L := zero_lt_one.trans hL1
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hconn : ConnectedSpace G.carrier := inferInstance
  obtain ⟨M₀, Bv, γo, c₁₂, C₁₉, cα, R3, R5, -, hγo, hc₁₂, hC₁₉, hcα, hR35, HO⟩ := W.size.objs
  obtain ⟨X₁, -, HX⟩ := W.size.sizes
  obtain ⟨X₂, c₂, hc₂, H2⟩ := W.second
  obtain ⟨crd, hcrd, HR⟩ := W.reads
  obtain ⟨Cu, cu, HU⟩ := W.uncut
  obtain ⟨Mc, Mg, a₉, ha₉, HGap, hMc⟩ := W.gap
  obtain ⟨hrG, hγR, -⟩ := id W.newR
  have hB₃ : 0 < W.K.B₃ := zero_lt_one.trans_le W.K.one_le_B₃
  -- the rate
  obtain ⟨κ₁, q1, q2, q3, q4, q5⟩ : ∃ κ₁ : ℝ, kappaL ≤ κ₁ ∧ 10 * PolymerGrid.kappa2 ≤ κ₁ ∧ 40 ≤ κ₁ ∧ 5 * (kappaC + 7) ≤ κ₁ ∧ (2 * (2 ^ 9 * (6 * Real.log 2 + 1)) + 1) / (17 / 20) ≤ κ₁ :=
    ⟨max kappaL (max (10 * PolymerGrid.kappa2) (max 40 (max (5 * (kappaC + 7)) ((2 * (2 ^ 9 * (6 * Real.log 2 + 1)) + 1) / (17 / 20))))), by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨κ₁, fun κ hκ => ?_⟩
  replace q1 := q1.trans hκ
  replace q2 := q2.trans hκ
  replace q3 := q3.trans hκ
  replace q4 := q4.trans hκ
  replace q5 := (div_le_iff₀' (by norm_num)).1 (q5.trans hκ)
  have hκp : 0 < 2 ^ 10 * κ := by linarith only [q3]
  -- the bound of the couplings
  have hpg : 0 < polymerGamma hG conn W.hr R₀ W.h28 W.P₀ W.good W.one_le_hS W.gridGood :=
    polymerGamma_pos hG conn W.hr R₀ W.h28 W.P₀ W.good W.one_le_hS W.gridGood
  obtain ⟨γF, hγF, u1, u2, u3, u4, u5, u6⟩ : ∃ γF : ℝ, 0 < γF ∧ γF ≤ W.γ₀ ∧ γF ≤ W.crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ)) ∧ γF ≤ γo ∧ γF ≤ c₁₂ * Real.exp (-(112 * (2 ^ 10 * κ))) ∧ γF ≤ W.γR ∧
      γF ≤ polymerGamma hG conn W.hr R₀ W.h28 W.P₀ W.good W.one_le_hS W.gridGood :=
    ⟨min W.γ₀ (min (W.crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ))) (min γo (min (c₁₂ * Real.exp (-(112 * (2 ^ 10 * κ)))) (min W.γR (polymerGamma hG conn W.hr R₀ W.h28 W.P₀ W.good W.one_le_hS W.gridGood))))),
      lt_min W.γ₀_pos (lt_min (mul_pos W.crl_pos (Real.exp_pos _)) (lt_min hγo (lt_min (mul_pos hc₁₂ (Real.exp_pos _)) (lt_min hγR hpg)))), by simp only [min_le_iff, le_refl, true_or, or_true, and_self]⟩
  replace u4 : γF * Real.exp (112 * (2 ^ 10 * κ)) ≤ c₁₂ := by
    have h := mul_le_mul_of_nonneg_right u4 (Real.exp_pos (112 * (2 ^ 10 * κ))).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
  obtain ⟨A, A1, A2, A3, A4, A5, A6⟩ := W.ν_pairs 1 κ le_rfl (by linarith only [q3])
  obtain ⟨m₀, HS⟩ := W.small κ q1 γF hγF u1 u2 1 le_rfl
  -- the radii as functions of the block size
  obtain ⟨α₁, hα₁⟩ : ∃ α₁ : ℕ → ℝ, ∀ e, α₁ e = stepα₁ (gamF W.CA R₀.L ((R₀.L : ℝ) ^ e) W.Fa.cGam' γF (W.cs * min γF W.cΓ / ((R₀.L : ℝ) ^ e) ^ (2 : ℕ))) W.a₆ W.b := ⟨_, fun _ => rfl⟩
  have hcA : 0 < W.cA ∧ 2 ≤ W.CA := by
    obtain ⟨𝔫, -, -, ⟨-, -, r3, r4, -⟩, -, -, -, -, hact, -⟩ := HS m₀ le_rfl _ _ _ _ rfl rfl le_rfl rfl
    rw [r3, r4] at hact
    exact ⟨hact.1, hact.2.2.1⟩
  have hcG := W.actGood.cGam'_pos
  have hγc : 0 < min γF W.cΓ := lt_min hγF W.cΓ_pos
  have hgF : ∀ e, 0 < gamF W.CA R₀.L ((R₀.L : ℝ) ^ e) W.Fa.cGam' γF (W.cs * min γF W.cΓ / ((R₀.L : ℝ) ^ e) ^ (2 : ℕ)) := fun e => by
    have h1 : 0 < min ((R₀.L : ℝ) * W.Fa.cGam') γF := lt_min (mul_pos hL0 hcG) hγF
    have h2 := W.cs_pos
    have h3 : 0 < W.CA := two_pos.trans_le hcA.2
    unfold gamF
    positivity
  have hα₁0 : ∀ e, 0 < α₁ e := fun e => by rw [hα₁]; exact mul_pos (by norm_num) (lt_min (hgF e) (lt_min W.a₆_pos W.b_pos))
  have hα₁g : ∀ e, 2 * α₁ e ≤ gamF W.CA R₀.L ((R₀.L : ℝ) ^ e) W.Fa.cGam' γF (W.cs * min γF W.cΓ / ((R₀.L : ℝ) ^ e) ^ (2 : ℕ)) := fun e => by
    have h := min_le_left (gamF W.CA R₀.L ((R₀.L : ℝ) ^ e) W.Fa.cGam' γF (W.cs * min γF W.cΓ / ((R₀.L : ℝ) ^ e) ^ (2 : ℕ))) (min W.a₆ W.b)
    rw [hα₁, stepα₁]
    linarith only [h]
  have hpow : ∀ e : ℕ, (1 : ℝ) ≤ (R₀.L : ℝ) ^ e := fun e => one_le_pow₀ hL1.le
  have evL : ∀ X : ℝ, ∀ᶠ e : ℕ in atTop, X ≤ (R₀.L : ℝ) ^ e := fun X => (tendsto_pow_atTop_atTop_of_one_lt hL1).eventually_ge_atTop X
  have evN : ∀ n : ℕ, ∀ᶠ e : ℕ in atTop, n ≤ R₀.L ^ e := fun n => (evL n).mono fun e h => by exact_mod_cast h
  have evα : ∀ (K : ℝ) {t : ℝ}, 0 < t → ∀ᶠ e : ℕ in atTop, K * α₁ e ≤ t := fun K t ht => by
    have h1 : Tendsto (fun e : ℕ => W.cs * min γF W.cΓ / ((R₀.L : ℝ) ^ e) ^ (2 : ℕ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_pow_atTop_atTop_of_one_lt hL1))
    have h2 : Tendsto α₁ atTop (𝓝 0) := squeeze_zero (fun e => (hα₁0 e).le) (fun e => by
      have h := (hα₁g e).trans (min_le_right _ _)
      have h' := hα₁0 e
      linarith only [h, h']) h1
    have h3 : Tendsto (fun e => K * α₁ e) atTop (𝓝 0) := by simpa only [mul_zero] using h2.const_mul K
    exact h3.eventually (eventually_le_nhds ht)
  -- the block size
  have hδI := W.Fa.δI_pos
  obtain ⟨M₁, -, HM₁⟩ := exists_blockThr hcA.1 hδI W.CA (κ := κ) (by linarith only [q3])
  have hbeta : 0 < betaRadius hG conn simple R₀ W.P₀ W.good := (beta_real_old G hG G.isClosed_mats conn (simple.simpleLie hG) R₀ W.P₀ W.good).choose_spec.1
  have hcoll : 0 < collectedRadius hG conn simple R₀ W.P₀ W.good := (collected_step G hG G.isClosed_mats conn (simple.simpleLie hG) R₀ W.P₀ W.good).choose_spec.1
  have hpair : 0 < pairRadius hG conn R₀ W.P₀ W.good hLh W.one_le_hS W.pairGrid :=
    lt_min (exists_regularTerms G hG G.isClosed_mats conn R₀ W.P₀ W.good hLh W.one_le_hS W.pairGrid).choose_spec.1 (exists_mem_pairSpace_of_upstream G hG G.isClosed_mats conn R₀ W.P₀ W.good hLh W.one_le_hS W.pairGrid).choose_spec.1
  have hrep := (rep_dev_lieC G hG G.isClosed_mats R₀ W.P₀ W.good).choose_spec.1
  have hroom : 0 < 1 / (64 * (13 + 3 * (1024 * (N : ℝ)))) * (1 / (1024 * Real.sqrt N * (R₀.L : ℝ) ^ 2)) := by positivity
  have hroom' : 0 < 1 / (1024 * Real.sqrt N * (R₀.L : ℝ) ^ 2) / 4 := by positivity
  obtain ⟨e₀, he₀⟩ := eventually_atTop.1 ((((eventually_ge_atTop (m₀ + W.eMc + 6 + W.mB + W.md + W.R₂)).and ((evN (R₀.L * (21 * R₀.L * R₀.L ^ W.mB) + 1)).and ((evN A.blockThreshold).and ((evN (2 * (27 + R₀.L) * R₀.L ^ W.ν.mc)).and
      ((evN ((24 + 2 * W.ν.RW) * R₀.L ^ W.ν.mw * R₀.L)).and ((evN ((24 + 2 * W.Fa.RW) * R₀.L ^ W.mF * R₀.L)).and ((evN ((20 + 2 * W.F.RW) * R₀.L * R₀.L ^ W.mF)).and (evN ((20 + 2 * W.Fa.RW) * R₀.L * R₀.L ^ W.mF * R₀.L))))))))).and
    ((evL (max X₁ ((12 * Real.log R₀.L + 1) / (27 / 2 * (W.F.δ / 4 / 2))))).and ((evL X₂).and ((evL M₀).and ((evL (2 ^ 14 * (2 ^ 10 * κ) / W.F.δ)).and ((evL M₁).and (evL (2 ^ 17 * (3 * (4 / 5 * κ + 1)) / W.Fa.δI)))))))).and
    (((evα 1 hbeta).and ((evα 1 hcoll).and ((evα ((R₀.L : ℝ) ^ 2) hpair).and ((evα ((R₀.L : ℝ) ^ 2) (lt_min W.hasClass.1 W.reps.2.2.2.1)).and ((evα ((R₀.L : ℝ) ^ 2) W.cag_pos).and ((evα ((R₀.L : ℝ) ^ 2) hcrd).and
      ((evα ((R₀.L : ℝ) ^ 3) hrep).and ((evα 1 hroom).and (evα 1 hroom'))))))))).and
    ((evα (20 * R₀.L) (Real.log_pos (by linarith only [W.hr.pos] : (1 : ℝ) < 1 + W.r))).and ((evα ((R₀.L : ℝ) ^ 2 * W.cs) W.moves.c_pos).and ((evα (Real.sqrt N * (R₀.L : ℝ) ^ 2 * W.cs) (by norm_num : (0 : ℝ) < 1 / 512)).and
      ((evα W.cs hc₂).and ((evα W.cs (mul_pos hcα (lt_min one_pos hγF))).and ((evL Mg).and ((evα W.cs ha₉).and (evL W.ref.δ₆⁻¹))))))))))
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨⟨⟨w1, w2, w3, w4, w5, w6, w7, w8⟩, w9, w10, w11, w12, w13, w15⟩, ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9⟩, x10, x11, x12, x13, x14, x15, x16, x17⟩ := he₀ e he
  rw [one_mul] at x1 x2 x8 x9
  replace w12 := (div_le_iff₀' W.F.δ_pos).1 w12
  -- the decay from layer to layer is small against `L¹²`
  have hω : (R₀.L : ℝ) ^ 12 * Real.exp (-(27 / 2 * (W.F.δ / 4 / 2) * (R₀.L ^ e : ℕ))) ≤ 1 / 2 := by
    have h1 := (div_le_iff₀' (by have := W.F.δ_pos; positivity)).1 ((le_max_right _ _).trans w9)
    have h2 : (R₀.L : ℝ) ^ 12 = Real.exp (12 * Real.log R₀.L) := by
      rw [show (12 : ℝ) * Real.log R₀.L = ((12 : ℕ) : ℝ) * Real.log R₀.L by norm_num, Real.exp_nat_mul, Real.exp_log hL0]
    have h3 : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    rw [h2, ← Real.exp_add, Nat.cast_pow]
    refine (Real.exp_le_exp.2 ?_).trans_eq h3
    linarith only [h1, Real.log_two_lt_d9]
  replace w15 := (div_le_iff₀' hδI).1 w15
  obtain ⟨w13, w14⟩ := HM₁ _ w13
  have hM0 : (0 : ℝ) < (R₀.L : ℝ) ^ e := pow_pos hL0 e
  have hM1 := hpow e
  -- the radii and the constant of the background
  obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = α₁ e := ⟨_, rfl⟩
  have ha₁0 : 0 < a₁ := ha₁ ▸ hα₁0 e
  have ha₁g := hα₁g e
  rw [← ha₁] at x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x16 ha₁g
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ = stepα₀ a₁ W.C₁₈ ((R₀.L : ℝ) ^ e) 1 := ⟨_, rfl⟩
  have hm18 : 1 ≤ max 1 W.C₁₈ := le_max_left _ _
  have ha₀0 : 0 < a₀ := by rw [ha₀, stepα₀]; positivity
  have ha₀M : 5 * max 1 W.C₁₈ * (R₀.L : ℝ) ^ e * a₀ = a₁ := by
    rw [ha₀, stepα₀, mul_one]
    exact mul_div_cancel₀ _ (by positivity)
  have ha₀L : (R₀.L : ℝ) ^ e * a₀ ≤ a₁ := by
    have h : 1 * ((R₀.L : ℝ) ^ e * a₀) ≤ 5 * max 1 W.C₁₈ * ((R₀.L : ℝ) ^ e * a₀) := mul_le_mul_of_nonneg_right (by linarith only [hm18]) (by positivity)
    rw [← ha₀M]
    linarith only [h]
  have ha₀₁ : a₀ ≤ a₁ := (le_mul_of_one_le_left ha₀0.le hM1).trans ha₀L
  obtain ⟨cloc, hcloc⟩ : ∃ cloc, cloc = W.cs * min a₀ (min γF W.cΓ) / ((R₀.L : ℝ) ^ e) ^ (2 : ℕ) := ⟨_, rfl⟩
  have hcs := W.cs_pos
  have hcloc0 : 0 < cloc := by
    have h := lt_min ha₀0 hγc
    rw [hcloc]
    positivity
  have hclocM : (R₀.L : ℝ) ^ e * cloc ≤ W.cs * a₁ := by
    have h1 : (R₀.L : ℝ) ^ e * cloc ≤ ((R₀.L : ℝ) ^ e) ^ 2 * cloc := by
      rw [sq, mul_assoc]
      exact le_mul_of_one_le_left (mul_pos hM0 hcloc0).le hM1
    have h2 : ((R₀.L : ℝ) ^ e) ^ 2 * cloc = W.cs * min a₀ (min γF W.cΓ) := by rw [hcloc]; exact mul_div_cancel₀ _ (by positivity)
    exact (h1.trans h2.le).trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans ha₀₁) hcs.le)
  have hcloc1 : cloc ≤ W.cs * a₁ := (le_mul_of_one_le_left hcloc0.le hM1).trans hclocM
  -- the constant of the regular terms
  obtain ⟨E', hE'⟩ : ∃ E', E' = stepE₀ W.Fa (Module.finrank ℝ (JacReal.VR hG)) R₀.L e κ := ⟨_, rfl⟩
  have hE'1 : 1 ≤ E' := by rw [hE']; exact le_max_left _ _
  obtain ⟨E₀, hE₀⟩ : ∃ E₀, E₀ = Real.exp (9 / 4 * κ) * E' := ⟨_, rfl⟩
  have hexp1 : 1 ≤ Real.exp (9 / 4 * κ) := Real.one_le_exp (by linarith only [q3])
  have hE'E : E' ≤ E₀ := by rw [hE₀]; exact le_mul_of_one_le_left (zero_le_one.trans hE'1) hexp1
  have hE₀1 : 1 ≤ E₀ := hE'1.trans hE'E
  obtain ⟨𝔫, εf₀, hεf₀, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩, hC₁₀, hcly, -, hops, hact, HV⟩ :=
    HS e (by omega) a₀ a₁ (2 * E₀) cloc (ha₁.trans (hα₁ e)) ha₀ (by rw [← hE']; linarith only [hE'E, hE₀1]) hcloc
  obtain ⟨rM', a₈, thr, C₁₀, csp, cly, C₁₈', q', F', mw', γ', CD, cA', CA', Cr'⟩ := 𝔫
  dsimp only at r1 r2 r3 r4 r5 r6 r7 r8 r9 hC₁₀ hcly hact
  obtain rfl := r1.symm
  obtain rfl := r2.symm
  obtain rfl := r3.symm
  obtain rfl := r4.symm
  obtain rfl := r5.symm
  obtain rfl := r6.symm
  obtain rfl := r7.symm
  obtain rfl := r8.symm
  obtain rfl := r9.symm
  -- the bound of the data
  have hX2 := (HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := R₀.L) hG W.hr).choose_spec.choose_spec.1
  have hmin : 0 < min (min W.K.a₁v (1 / 48 / Real.sqrt N)) (min (W.K.a₀v / (14 * N)) (min W.cb W.cd)) :=
    lt_min (lt_min W.K.a₁v_pos (by positivity)) (lt_min (div_pos W.K.a₀v_pos (by positivity)) (lt_min W.isBoundaryField.1 W.cd_pos))
  have hmean : 0 < GaugeGroup.meanRadiusOf W.r := GaugeGroup.meanRadiusOf_pos W.hr.pos
  obtain ⟨c, ⟨⟨s1, s2, s3, s4, s5⟩, s6, s7, s8⟩, hc⟩ := ((((eventually_mul_le_nhdsGT (4 * W.K.B₃) W.K.a₁v_pos).and ((eventually_mul_le_nhdsGT W.K.B₃ (regAvgSmallConst_pos (G := G) W.hr.pos R₀.Lpos)).and ((eventually_mul_le_nhdsGT 1 W.εBF_pos).and
      ((eventually_mul_le_nhdsGT W.K.B₃ hcloc0).and (eventually_mul_le_nhdsGT 1 W.cd_pos))))).and ((eventually_mul_le_nhdsGT (2 * ((R₀.L : ℝ) ^ 2 * W.K.B₃)) (half_pos hX2)).and
    ((eventually_mul_le_nhdsGT ((HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := R₀.L) hG W.hr).choose_spec.choose * (2 * ((R₀.L : ℝ) ^ 2 * W.K.B₃))) (half_pos hmin)).and
      (eventually_mul_le_nhdsGT (Real.sqrt N * (6 * (((R₀.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * W.K.B₃))) (half_pos hmean))))).and self_mem_nhdsWithin).exists
  have hc : 0 < c := hc
  rw [one_mul] at s3 s5
  -- the operators of the walks
  have hobj : StepObjsAt hG R₀ W.P₀ W.rM W.F W.mF e γF Bv (2 ^ 10 * κ) c₁₂ C₁₉ (R3 (2 ^ 10 * κ)) (R5 (2 ^ 10 * κ)) cloc W.C₁₇ := by
    intro S n a1 a2 hj a3 a4 a5 hmw' hC ΩD _ b1 Q b2 b3 b4 b5 Wd b6 b7 U b8 b9 b10 b11
    have hSM : (S.L : ℝ) ^ S.mM = (R₀.L : ℝ) ^ e := by rw [a1, a2]
    exact HO γF hγF u3 S n a1 hj a3 a4 a5 (by rw [hSM]; exact w11) hmw' hC ΩD b1 Q b2 b3 b4 (b5.trans W.β_eq) Wd (W.RW_eq ▸ b6) b7 U cloc hcloc0 (by rw [hSM]; exact hclocM.trans x14) b8 b9 b10 b11
      (2 ^ 10 * κ) hκp.le (by rw [hSM]; exact w12) u4
  obtain ⟨C₁₉', hC₁₉', hobj⟩ := hobj.exists_pos hC₁₉
  have hsq : (1 : ℝ) ≤ (R₀.L : ℝ) ^ 2 := one_le_pow₀ hL1.le
  have hLsq : (R₀.L : ℝ) ≤ (R₀.L : ℝ) ^ 2 := le_self_pow₀ hL1.le two_ne_zero
  have hsm : ∀ {t : ℝ}, (R₀.L : ℝ) ^ 2 * a₁ ≤ t → (R₀.L : ℝ) ^ 2 * a₀ ≤ t ∧ (R₀.L : ℝ) * a₁ ≤ t := fun h =>
    ⟨(mul_le_mul_of_nonneg_left ha₀₁ (by positivity)).trans h, (mul_le_mul_of_nonneg_right hLsq ha₁0.le).trans h⟩
  let S : ActionStage G R₀.L κ e :=
    { hG := hG, conn := conn, simple := simple, R₀ := R₀, L_eq := rfl, L49 := L49, P₀ := W.P₀, good := W.good, one_le_hS := W.one_le_hS, gridGood := W.gridGood, hL := hS R₀, L_half := hLh, one_le_hL := W.one_le_hS
      pairGrid := W.pairGrid, mB := W.mB, box := W.box, mB_le := by omega, box_lt := w2, ν := W.ν, A := A, A_eq := ⟨A1, A3, A4, A5, A6⟩, ϱ_eq := W.ν_ϱ, threshold_le := w3, block_le := w4
      βd_le := W.βd_le, r := W.r, hr := W.hr, K := W.K, hK := W.hK, eMc := W.eMc, eMc_le := by omega, L_mul_le := W.L_mul_le, O := W.O, B := W.B, isOldTests := W.isOldTests, isBoundaryChange := W.isBoundaryChange
      C₁₂_pos := W.C₁₂_pos, fieldClose := W.fieldClose, c_bc_le := W.c_bc_le, cb := W.cb, Cb := W.Cb', δb := W.δb, isBoundaryField := W.isBoundaryField, cp := W.cp, Cp := W.Cp, isLayerPlaq := W.isLayerPlaq, cb_le := W.cb_le
      cr := W.cr, cr_pos := W.cr_pos, isReference := W.isReference, cd := W.cd, cd_pos := W.cd_pos, isBoundaryDefined := W.isBoundaryDefined, B₃_eq := W.K.one_le_B₃, εBF := W.εBF, εBF_pos := W.εBF_pos
      cloc := cloc, cloc_pos := hcloc0, cs := c, cs_pos := hc, cs_a₁v := s1, cs_avg := s2, cs_εBF := s3, cs_cloc := s4, cs_cd := s5
      𝔫 := ⟨W.rM, a₈, thr, C₁₀, _, cly, W.C₁₈, W.q, W.Fa, W.mF, γF, CD, W.cA, W.CA, Cr'⟩, εmax := εf₀, εmax_pos := hεf₀, ref := W.ref, Ct_pos := W.Ct_pos, Cs_ge := W.Cs_ge, reference := W.reference, inv_M_le := by rw [Nat.cast_pow]; exact inv_le_of_inv_le₀ W.reference.δ₆_pos x17
      stepData := W.stepData, rM_eq := W.rM_eq
      ᾱ₀ := a₀, ᾱ₁ := a₁, ᾱ₀_pos := ha₀0, ᾱ₁_pos := ha₁0, E₀ := E₀, one_le_E₀ := hE₀1, E' := E', E'_le := hE₀.ge, κ_ge := q2, κ_40 := q3, κ_L := q1
      pots := fun k n => (HV k n).choose, steps := fun k n => by rw [A2, hE']; exact (HV k n).choose_spec.choose_spec, ops := hops, cGam_le := W.cGam_le, γ_le := u6
      ᾱ_le_beta := ⟨ha₀₁.trans x1, x1⟩, ᾱ_le_collected := ⟨ha₀₁.trans x2, x2⟩, pair_le₀ := (hsm x3).1, pair_le₁ := (hsm x3).2, F := W.F
      croot := W.croot, Kroot := W.Kroot, roots := W.roots, crep₅ := W.crep₅, crepdl := W.crepdl, Crep := W.Crep, crep := W.crep, reps := W.reps, explicitReps := W.explicitReps, cgau := W.cgau, Cgau := W.Cgau, margin := W.margin
      ccls := W.ccls, hasClass := W.hasClass, ᾱ_class := hsm x4, κ_rate := q5, mw_block := w5
      second := fun S n a1 a2 a3 a4 a5 a6 hmw' hC ΩD a7 a8 Wd a9 U b1 b2 b3 b4 =>
        H2 S n a1 a3 a4 a5 a6 (by rw [a1, a2]; exact w10) hmw' hC ΩD a7 a8 _ Wd a9 U cloc hcloc0.le (hcloc1.trans x13) b1 b2 b3 b4
      pair_exp := by
        rw [A2, mul_one, Nat.cast_pow, mul_assoc]
        have h : 20 * (R₀.L : ℝ) * ((R₀.L : ℝ) ^ e * a₀) ≤ Real.log (1 + W.r) := (mul_le_mul_of_nonneg_left ha₀L (by positivity)).trans x10
        have h' := Real.exp_le_exp.2 h
        rw [Real.exp_log (by linarith only [W.hr.pos])] at h'
        linarith only [h'], agree := fun S Q a1 a2 a3 a4 a5 R' hR' Ω' h0 h1 h2 h3 h4 {j} hj =>
        W.agree S Q a1 a3 a4 (by rw [a1, a2, a5]; exact w4) R' hR' Ω' h0 h1 h2 h3 h4 hj (by rw [a1]; exact (hsm x5).1) (by rw [a1]; exact (hsm x5).2)
      r₀R := W.r₀R, γR := W.γR, c₅ := W.c₅, cdl := W.cdl, Crm := W.Crm, newR := W.newR, γR_le := u5, h28 := W.h28, rM_pos := W.rM_pos, γF_pos := hγF, RW_ge := by rw [W.RW_eq]; omega
      RW_le := by show W.F.RW ≤ W.Fa.RW; rw [W.RW_eq, W.actGood.RW_eq]; omega
      RX_ge := W.RX_eq.ge, RW_ne := by rw [W.RW_eq, W.RX_eq]; omega
      F_e := W.F_e, F_β := A1.trans (W.ν_β.trans W.β_eq.symm), βd_eq := A1.trans W.ν_β, ccube_le := W.ccube_le, cGam_F := W.cGam_F, mw_ge := W.size.three_le, RWM := w7, omega := hω
      walk_low := W.walk_low, walk_mw := W.walk_mw, walk_c := W.walk_c, sizes := fun S n a1 a2 a3 a4 a5 a6 => HX S n a1 a3 a4 a5 a6 (by rw [a1, a2]; exact (le_max_left _ _).trans w9)
      Bv := Bv, κp := 2 ^ 10 * κ, c₁₂ := c₁₂, C₁₉ := C₁₉', a₃ := R3 (2 ^ 10 * κ), a₅ := R5 (2 ^ 10 * κ), C₁₇ := W.C₁₇, C₁₉_pos := hC₁₉', objs := hobj, source_c := W.source_c, κ_created := q4, κp_ge := le_rfl
      cA_pos := hcA.1, C₁₀_pos := hC₁₀, C₁₈_pos := W.C₁₈_pos, c₁₂_pos := hc₁₂, gam_pos := hgF e, space_sum := by rw [A2, one_mul]; linarith only [ha₀₁, ha₁g], space_five := by
        rw [← ha₀M, mul_assoc, mul_assoc (5 * _)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (by positivity), rep_le₀ := (mul_le_mul_of_nonneg_left ha₀₁ (by positivity)).trans x7, rep_le₁ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1.le (by norm_num)) ha₁0.le).trans x7 }
  have hκc : 5 * (kappaC + 1) ≤ κ := by linarith only [q4]
  have hunc : (20 + 2 * W.Fa.RW) * R₀.L * R₀.L ^ W.mF ≤ R₀.L ^ (e - 1) := by
    refine Nat.le_of_mul_le_mul_right (w8.trans_eq ?_) R₀.Lpos
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  refine ⟨S, ⟨rfl, rfl, rfl, rfl⟩, ⟨
    { c₀ := W.c₀, C₀ := W.C₀, Cb := W.Cb, c5' := W.c5', B2' := W.B2', cw := W.cw, Cw := W.Cw, mP := W.mP, mW := W.mW, md := W.md, R₂ := W.R₂, Nw := W.Nw
      actGood := by show W.Fa.IsGood R₀.L A.βd _; rw [A1, W.ν_β]; exact W.actGood, κM := w13, block_act := w6, exp_adm := W.exp_adm, exp_parts := W.exp_parts, exp_weight := W.exp_weight, moves := W.moves, c₀_le := W.c₀_le, c₀_log := W.c₀_log
      cloc_move := (mul_le_mul_of_nonneg_left hcloc1 (by positivity)).trans (by rw [← mul_assoc]; exact x11), cloc_le := by rw [← mul_assoc]; exact (mul_le_mul_of_nonneg_left hcloc1 (by positivity)).trans (by rw [← mul_assoc]; exact x12), weight := W.weight, weight_low := W.weight_low, gap := ⟨Mc, Mg, a₉, HGap, hMc, x15, hclocM.trans x16⟩, c5'_pos := W.c5'_pos, B2'_nonneg := W.B2'_nonneg, cw_pos := W.cw_pos, Cw_pos := W.Cw_pos, a₃_pos := (hR35 _).1, a₅_pos := (hR35 _).2
      walk := W.walk, Cb_pos := W.Cb_pos, md_le := W.md_le, Nw_le := W.Nw_le, R₂_le := (by omega : W.R₂ ≤ e - W.md).trans ((Nat.lt_pow_self hL2).le.trans (Nat.le_mul_of_pos_left _ (by norm_num)))
      actConst := hact, cly_pos := hcly, act_exp := w14, stepParts := fun D d1 d2 d3 => W.stepParts D d1 d2 d3 hγF hκp hc₁₂ hC₁₉'.le
      uncut := ⟨Cu, cu, fun D d1 d2 => HU D d1 d2 hγF hunc (by omega) hκc w15⟩
      reads := HR (by omega) w2 ha₀0 ha₁0 (hsm x6).1 (hsm x6).2, room₀ := ha₀₁.trans x8, room₁ := x9, cs_data := le_of_eq_of_le (by ring) s6, cs_min := le_of_eq_of_le (by ring) s7, cs_mean := le_of_eq_of_le (by ring) s8 }⟩⟩

end CoreLean.WilsonLoop

end
