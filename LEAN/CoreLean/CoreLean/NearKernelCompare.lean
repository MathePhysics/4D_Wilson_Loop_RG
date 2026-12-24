module

public import CoreLean.NearKernelIdent
public import CoreLean.NearFunctionInv
public import CoreLean.NearFunctionWard
public import CoreLean.NearCrossTerms
public import CoreLean.NearFarPairs
public import CoreLean.ActionWard

@[expose] public section

/-! # The coefficient of the near function against the torus kernel

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison", up to "Adding the four estimates,
the coefficient of `Φ_□` is `K_𝕋(x' − x) + ε₀(b, c)`".

For bonds `b`, `c` of `Q` with `x ∈ □`, the second derivative of `Φ_□` at `0` in the directions `X'1_b`, `Y'1_c` is
`(NΠ(b̃, c̃) − β_jΠ^a(b̃, c̃) + ε)ntr X'Y'`, with the coefficients `Π` of the torus function and `Π^a` of the action at the
same bonds `b̃`, `c̃` of the torus, and `ε` is bounded by the three estimates of the proof:
* the terms with the data of the lower layers, which are at the distance `2R` from the terms (`cross_term_bound`,
  `remD_cube4`, `remD_bound`), at most `K₀²(Σ_iΦ⁰_i)e^{−δ₆R}(2C_S + C_S²)`;
* the terms of the torus with domains `X ⊄ □^{∼2}` (`far_pairs_bound`, the far condition `far_pair_geom`);
* the action terms with `z ∉ 𝒵_□` (`far_actions_bound`),
each multiplied by `τ = |T₀|²/|ntr T₀²|` for a fixed hermitian `T₀ ≠ 0` of `𝔤^c`, at which the identity of the
coefficients (`coeff_identity`) is evaluated.
* `nfPhi_sum_mono`, `torus_action_analyticAt`, `kernel_compare`. -/

open Set Metric Filter Topology
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages BlockFormDirichlet WalkLocal StepCubes RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- The sum of the numbers of the terms increases with the number of the action terms. -/
lemma nfPhi_sum_mono {S : SeqDom} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k} (E₀ κ : ℝ)
    {Φz Φz' : ℝ} (h : Φz ≤ Φz') :
    ∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ Φz i ≤ ∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ Φz' i :=
  Finset.sum_le_sum fun i _ => by rcases i with i | i <;> simp [nfPhi, h]

/-- **The action terms of the torus are holomorphic at `0`.** -/
lemma torus_action_analyticAt {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}
    (c_u : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q) (h : Site (SequenceAverages.N0 S) → ℝ) (a : ℂ) :
    AnalyticAt ℂ (fun B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG =>
      a * actionW h (zoneE c_u (dataL hG _ B))) 0 := by
  have e : (fun B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG => actionW h (zoneE c_u (dataL hG _ B))) =
      (fun A => actionW h (expMul (aC (zoneT S Q univ j hj)) A RelativeAverage.oneC)) ∘ zoneH c_u ∘ coeL S Q hj := by
    funext B
    simp only [Function.comp, zoneE_eq_expMul]
    rfl
  refine analyticAt_const.mul ?_
  rw [e]
  refine (analyticAt_actionW_expMul _ h RelativeAverage.oneC _).comp ?_
  refine AnalyticAt.comp ?_ ((coeL S Q hj).analyticAt 0)
  have hc : coeL S Q hj 0 = dataL hG _ (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) := rfl
  rw [hc]
  exact zoneH_analyticAt (c := c_u) (by rw [norm_dataL, norm_zero]; exact hr) (fun cb => (G.lieCSubmodule hG).zero_mem)

open Classical in
/-- **The coefficient of the near function against the torus coefficients** (see the module documentation). -/
theorem kernel_compare (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) :
    ∃ a₆ c₁₅ c₂₀ C₂₀ CS τ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < c₂₀ ∧ 0 < C₂₀ ∧ 0 ≤ CS ∧ 0 ≤ τ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
    ∀ (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM), Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) (hj : j ≤ S.k)
      (c : ZoneChart S Q (cube0 S n k) j hj) (c_u : ZoneChart S Q univ j hj), 3 ≤ ngR S n j →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → c₁₅ * min α₀ α₁ ≤ 1 / 32 → 0 < E₀ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
    ∀ (T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (βj : ℝ)
      (P Pa : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ),
      (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
        polForm S c_u T.E B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat))) →
      (∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
        actForm S Q hj c_u B₁ B₂ = ∑ b, ∑ b', Pa b b' * ntr ((B₁ b : Mat) * (B₂ b' : Mat))) →
    ∀ b b' : BondQ nq (ngR S n j), lpt b.1.1 ∈ RetainedNear.cube nq (ngR S n j) →
      ∃ ε : ℂ, (∀ X' Y' : G.lieCSubmodule hG,
        iteratedFDeriv ℂ 2 (Wsum (nfW c T.E βj)) 0
            ![Pi.single (nBond Q (by omega) k hjn hM b) X', Pi.single (nBond Q (by omega) k hjn hM b') Y'] =
          ((N : ℂ) * P (torusBond (nBond Q (by omega) k hjn hM b) rfl) (torusBond (nBond Q (by omega) k hjn hM b') rfl) -
            (βj : ℂ) * Pa (torusBond (nBond Q (by omega) k hjn hM b) rfl) (torusBond (nBond Q (by omega) k hjn hM b') rfl) +
            ε) * ntr ((X' : Mat) * (Y' : Mat))) ∧
        ‖ε‖ ≤ τ * ((C₂₀ / min α₀ α₁) ^ 2 * (∑ i : NFIdx S hj n k,
            nfPhi (S := S) E₀ κ (|βj| * (1600 * (c₁₅ * min α₀ α₁) ^ 2)) i) *
            Real.exp (-(P₀.δ / 2) * ngR S n j) * (2 * CS + CS ^ 2) +
          (C₂₀ / min α₀ α₁) ^ 2 * Real.exp (3 / 2) * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
            (2 / (1 - Real.exp (-(min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4)))) ^ 4 * E₀ *
            (Real.exp (1 / 2) * Real.exp (-(min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 2) * (ngR S n j - 1))) +
          |βj| * (C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * Real.exp (6 * (P₀.δ / 2)) *
            Real.exp (-(P₀.δ / 2) * (ngR S n j - 1)) * (2 / (1 - Real.exp (-(P₀.δ / 2 / 2 / 4)))) ^ 4) := by
  classical
  obtain ⟨a₁, c₁, c₂₀, C₁, ha₁, hc₁, hc₂₀, hC₁, hNT⟩ := nf_terms G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₂, c₂, ci, ha₂, hc₂, hci, hINV⟩ := nf_inv G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₃, κ₃, r₃, ha₃, hκ₃, hr₃, hNC⟩ := near_compose G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₄, c₄, c₂₀₄, C₄, ha₄, hc₄, -, hC₄, hCT⟩ := cross_term_bound G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₅, C₅, ha₅, hC₅, hFP⟩ := far_pairs_bound G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₇, c₇, c₂₀₇, C₇, ha₇, hc₇, -, hC₇, hFA⟩ := far_actions_bound G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨CS, hCS, hRB⟩ := remD_bound G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₈, c₁₅₈, c₈, C₈, ha₈, -, hc₈, -, hND⟩ := near_derivatives G hG hGc hconn R₀ P₀ hP₀
  -- the hermitian matrix `T₀`
  obtain ⟨-, X₀, hX₀, Y₀, -, hXY⟩ := id hsimple
  have hstar : ∀ X ∈ G.lieCSubmodule hG, Xᴴ ∈ G.lieCSubmodule hG := fun X hX =>
    GaugeGroup.conjTranspose_mem_lieC hX
  have hX₀0 : X₀ ≠ 0 := fun h => hXY (by rw [h]; simp)
  obtain ⟨T₀, hT₀, hT₀0, hT₀h⟩ := exists_herm _ hstar hX₀ hX₀0
  have htr : Matrix.trace (T₀ * T₀ᴴ) ≠ 0 := fun h => hT₀0 (Matrix.trace_mul_conjTranspose_self_eq_zero_iff.1 h)
  have htr' : Matrix.trace (T₀ * T₀) ≠ 0 := by rwa [hT₀h] at htr
  have hNz : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have hntr : ntr (T₀ * T₀) ≠ 0 := by
    unfold ntr; exact mul_ne_zero (inv_ne_zero hNz) htr'
  have hntr0 : 0 < ‖ntr (T₀ * T₀)‖ := norm_pos_iff.2 hntr
  set T₀' : G.lieCSubmodule hG := ⟨T₀, hT₀⟩ with hT₀'
  refine ⟨min (min (min a₁ a₂) (min a₃ a₄)) (min (min a₅ a₇) a₈), max (max c₁ c₂) (max c₄ c₇), c₂₀,
    max (max C₁ C₄) (max C₅ C₇), CS, ‖T₀'‖ ^ 2 / ‖ntr (T₀ * T₀)‖,
    lt_min (lt_min (lt_min ha₁ ha₂) (lt_min ha₃ ha₄)) (lt_min (lt_min ha₅ ha₇) ha₈),
    lt_max_of_lt_left (lt_max_of_lt_left hc₁), hc₂₀, lt_max_of_lt_left (lt_max_of_lt_left hC₁), hCS,
    by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn hj c c_u hR3 α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hc32 hE₀ hκ T βj P Pa
    hP hPa b b' hbQ
  have hnk : n ≤ S.k := by omega
  have hR2 : 2 ≤ ngR S n j := by linarith
  set mn := min α₀ α₁ with hmn
  set Cm := max (max C₁ C₄) (max C₅ C₇) with hCm
  set cm := max (max c₁ c₂) (max c₄ c₇) with hcm
  have hmn0 : 0 < mn := lt_min hα₀ hα₁
  have hmn1 : mn ≤ α₀ := min_le_left _ _
  have hmn2 : mn ≤ α₁ := min_le_right _ _
  -- the constants
  have hA : ∀ x, x ≤ min (min (min a₁ a₂) (min a₃ a₄)) (min (min a₅ a₇) a₈) →
      x ≤ a₁ ∧ x ≤ a₂ ∧ x ≤ a₃ ∧ x ≤ a₄ ∧ x ≤ a₅ ∧ x ≤ a₇ ∧ x ≤ a₈ := fun x hx =>
    ⟨hx.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      hx.trans ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      hx.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      hx.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))),
      hx.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))),
      hx.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))),
      hx.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨hα₀1, hα₀2, hα₀3, hα₀4, hα₀5, hα₀7, hα₀8⟩ := hA α₀ hα₀a
  obtain ⟨hα₁1, hα₁2, hα₁3, hα₁4, hα₁5, hα₁7, hα₁8⟩ := hA α₁ hα₁a
  have hc1m : c₁ ≤ cm := (le_max_left _ _).trans (le_max_left _ _)
  have hc2m : c₂ ≤ cm := (le_max_right _ _).trans (le_max_left _ _)
  have hc4m : c₄ ≤ cm := (le_max_left _ _).trans (le_max_right _ _)
  have hc7m : c₇ ≤ cm := (le_max_right _ _).trans (le_max_right _ _)
  have hC1m : C₁ ≤ Cm := (le_max_left _ _).trans (le_max_left _ _)
  have hC4m : C₄ ≤ Cm := (le_max_right _ _).trans (le_max_left _ _)
  have hC5m : C₅ ≤ Cm := (le_max_left _ _).trans (le_max_right _ _)
  have hC7m : C₇ ≤ Cm := (le_max_right _ _).trans (le_max_right _ _)
  have h32 : ∀ c', c' ≤ cm → c' * mn ≤ 1 / 32 := fun c' hc' =>
    (mul_le_mul_of_nonneg_right hc' hmn0.le).trans hc32
  -- the near function: holomorphy, invariance, `nf_ward`
  have hNTi := fun i => hNT S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c hR2 hα₀ hα₁ hα₀1 hα₁1 (h32 c₁ hc1m) T βj i
  have hΦan : ∀ B, ‖B‖ < 2 * c₂₀ * mn → AnalyticAt ℂ (Wsum (nfW c T.E βj)) B := fun B hB => by
    show AnalyticAt ℂ (fun B => ∑ i, nfW c T.E βj i B) B
    exact Finset.analyticAt_fun_sum _ fun i _ => ((hNTi i).2.1 B hB).1
  obtain ⟨m, hm, hd1, hward⟩ := nf_ward hGc hsimple (Wsum (nfW c T.E βj)) (ρ₀ := 2 * c₂₀ * mn) (s := ci * mn)
    (by positivity) (by positivity) hΦan fun lam B hl hB W hW => by
      show ∑ i, nfW c T.E βj i W = ∑ i, nfW c T.E βj i B
      exact Finset.sum_congr rfl fun i _ => hINV S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c hR2 hα₀ hα₁ hα₀2 hα₁2
        (h32 c₂ hc2m) T βj i lam B hl hB W hW
  -- the near part of the torus function through the data map
  have heq : (fun B => Wsum (nfW c T.E βj) (projL hG (calB (k := k) c_u B))) =ᶠ[𝓝 0] fNear n k c_u T.E βj := by
    filter_upwards [Metric.ball_mem_nhds (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)
      (lt_min hr₃ (mul_pos hκ₃ hmn0))] with B hB
    exact hNC S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c_u c hR2 hα₀ hα₁ hα₀3 hα₁3 T βj B (mem_ball_zero_iff.1 hB)
  -- the terms of the torus function are holomorphic at `0`
  obtain ⟨hvU, -, htermsU⟩ := hND S Q hSL hSame hϱ hM hβd (n := j) (j := j) hj hj1 le_rfl (Z := univ)
    (isCubeUnion_univ S S.mM (j - 1)) c_u
  have hr : 0 < Q.P.C_d * cubeEps S Q := by
    have h := (hvU (X' := ∅) (fun z hz => absurd hz (Set.notMem_empty z)) (Sb := 0) hα₀ hα₁ hα₀8 hα₁8
      (fun _ => (0 : ℂ)) (fun A _ => ⟨analyticAt_const, by simp⟩)).1
    exact lt_trans (by positivity) h
  have hcdT : ∀ y : Site (nn (hS S) S.mT S.k j), ∀ X ∈ polDomains S hj (levelPoint S j y),
      ContDiffAt ℂ 2 (nearTerm c_u T.E X (levelPoint S j y)) 0 := fun y X hX => by
    obtain ⟨-, -, hAnB, -⟩ := htermsU ((mem_polDomains S hj _ X).1 hX).1 (fun _ _ w hw => absurd (mem_univ w) hw)
      hα₀ hα₁ hα₀8 hα₁8 T (levelPoint S j y)
      ⟨RetainedGauge.levelPoint_mem_lattice S hj y, ((mem_polDomains S hj _ X).1 hX).2⟩
    exact (hAnB 0 (by rw [norm_zero]; positivity)).1.contDiffAt
  have hcdP : ContDiffAt ℂ 2 (polPhi S c_u T.E) 0 := by
    rw [polPhi_eq_sum]
    exact ContDiffAt.sum fun y _ => ContDiffAt.sum fun X hX => hcdT y X hX
  have hcdA : ContDiffAt ℂ 2 (actPhi S Q hj c_u) 0 :=
    (actPhi_analyticAt' c_u 0 (by rw [norm_zero]; exact hr)).contDiffAt
  have hcdAct : ∀ z : Site (SequenceAverages.N0 S), ContDiffAt ℂ 2
      (fun B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG =>
        -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B))) 0 := fun z =>
    (torus_action_analyticAt c_u hr _ _).contDiffAt
  have hFar_eq : fFar n k c_u T.E βj =
      (fun B => ∑ y : Site (nn (hS S) S.mT S.k j),
        ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (fun X => ¬ X ⊆ cube2 S n k),
          nearTerm c_u T.E X (levelPoint S j y) B) +
      (fun B => ∑ z ∈ Finset.univ.filter (fun z : Site (SequenceAverages.N0 S) =>
          Blocks.InLat S.L j z ∧ z ∉ zBox S n k j),
        -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B))) := by
    funext B; rfl
  have hcdF1 : ContDiffAt ℂ 2 (fun B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG =>
      ∑ y : Site (nn (hS S) S.mT S.k j),
        ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (fun X => ¬ X ⊆ cube2 S n k),
          nearTerm c_u T.E X (levelPoint S j y) B) 0 :=
    ContDiffAt.sum fun y _ => ContDiffAt.sum fun X hX => hcdT y X (Finset.mem_filter.1 hX).1
  have hcdF2 : ContDiffAt ℂ 2 (fun B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG =>
      ∑ z ∈ Finset.univ.filter (fun z : Site (SequenceAverages.N0 S) => Blocks.InLat S.L j z ∧ z ∉ zBox S n k j),
        -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B))) 0 :=
    ContDiffAt.sum fun z _ => hcdAct z
  have hcdF : ContDiffAt ℂ 2 (fFar n k c_u T.E βj) 0 := by
    rw [hFar_eq]; exact hcdF1.add hcdF2
  -- the identity of the coefficients at `T₀`
  have hci := coeff_identity G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c_u T.E βj
    (Wsum (nfW c T.E βj)) (ρΦ := 2 * c₂₀ * mn) (by positivity) hΦan hd1 hward m hm heq P Pa hP hPa hcdP hcdA hcdF
    (nBond Q hnk k hjn hM b) (nBond Q hnk k hjn hM b') rfl rfl T₀' T₀'
  refine ⟨(N : ℂ) * m (nBond Q hnk k hjn hM b) (nBond Q hnk k hjn hM b') -
    ((N : ℂ) * P (torusBond (nBond Q hnk k hjn hM b) rfl) (torusBond (nBond Q hnk k hjn hM b') rfl) -
      (βj : ℂ) * Pa (torusBond (nBond Q hnk k hjn hM b) rfl) (torusBond (nBond Q hnk k hjn hM b') rfl)),
    fun X' Y' => ?_, ?_⟩
  · rw [hm, single_sum m Matrix.trace (Matrix.trace_zero _ _), trace_eq_ntr]
    ring
  -- the bound of `ε`
  have hv : ‖(Pi.single (torusBond (nBond Q hnk k hjn hM b) rfl) T₀' :
      LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)‖ = ‖T₀'‖ := Pi.norm_single _
  have hw : ‖(Pi.single (torusBond (nBond Q hnk k hjn hM b') rfl) T₀' :
      LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG)‖ = ‖T₀'‖ := Pi.norm_single _
  have hv' : ‖(Pi.single (nBond Q hnk k hjn hM b) T₀' :
      LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG)‖ = ‖T₀'‖ := Pi.norm_single _
  have hrv := hRB S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c_u
    (Pi.single (torusBond (nBond Q hnk k hjn hM b) rfl) T₀')
  have hrw := hRB S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c_u
    (Pi.single (torusBond (nBond Q hnk k hjn hM b') rfl) T₀')
  rw [hv] at hrv
  rw [hw] at hrw
  have hT0 : 0 ≤ ‖T₀'‖ := norm_nonneg _
  -- the cross terms
  have hK4 : (C₄ / mn) ^ 2 ≤ (Cm / mn) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hC4m hmn0.le) 2
  have hSum0 : 0 ≤ ∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ (|βj| * (1600 * (c₄ * mn) ^ 2)) i :=
    Finset.sum_nonneg fun i _ => by rcases i with i | i <;> simp only [nfPhi] <;> positivity
  have hSumM : ∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ (|βj| * (1600 * (c₄ * mn) ^ 2)) i ≤
      ∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ (|βj| * (1600 * (cm * mn) ^ 2)) i :=
    nfPhi_sum_mono E₀ κ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc4m hmn0.le) 2) (by norm_num)) (abs_nonneg _))
  have hcross : ∀ a w' : LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG,
      (∀ cb, a cb ≠ 0 → cb.val.2.1 ∉ cube4 S n k) →
      ‖fderiv ℂ (fderiv ℂ (Wsum (nfW c T.E βj))) 0 a w'‖ ≤
        (Cm / mn) ^ 2 * (∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ (|βj| * (1600 * (cm * mn) ^ 2)) i) *
          Real.exp (-(P₀.δ / 2) * ngR S n j) * (‖a‖ * ‖w'‖) := fun a w' ha => by
    have h := hCT S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c hR3 hα₀ hα₁ hα₀4 hα₁4 (h32 c₄ hc4m) hE₀.le T βj a w' ha
    have e2 : iteratedFDeriv ℂ 2 (Wsum (nfW c T.E βj)) 0 ![a, w'] =
        fderiv ℂ (fderiv ℂ (Wsum (nfW c T.E βj))) 0 a w' := by
      rw [iteratedFDeriv_two_apply]; rfl
    rw [e2] at h
    refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hK4 hSumM hSum0 (by positivity)) (Real.exp_pos _).le) (by positivity))
  have hsym : ∀ x y, fderiv ℂ (fderiv ℂ (Wsum (nfW c T.E βj))) 0 x y =
      fderiv ℂ (fderiv ℂ (Wsum (nfW c T.E βj))) 0 y x := fun x y => by
    have h := RetainedNear.iteratedFDeriv_perm (f := Wsum (nfW c T.E βj))
      (isOpen_ball (x := 0) (ε := 2 * c₂₀ * mn))
      (fun B hB => hΦan B (mem_ball_zero_iff.1 hB)) (mem_ball_self (by positivity)) ![x, y] (Equiv.swap 0 1)
    have e : (![x, y] ∘ Equiv.swap 0 1 : Fin 2 → _) = ![y, x] := by funext i; fin_cases i <;> rfl
    rw [e, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at h
    simpa using h.symm
  have hfar4 : ∀ v : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      ∀ cb, remD (k := k) c_u v cb ≠ 0 → cb.val.2.1 ∉ cube4 S n k := fun v cb hcb hin =>
    hcb (remD_cube4 G hG hGc hconn R₀ P₀ hP₀ S Q hSL hSame hϱ hM hβd hn k hj1 hjn hj c_u v cb hin)
  have hx1 := hcross (remD (k := k) c_u (Pi.single (torusBond (nBond Q hnk k hjn hM b) rfl) T₀')) (Pi.single (nBond Q hnk k hjn hM b') T₀') (hfar4 _)
  have hx2 := hcross (remD (k := k) c_u (Pi.single (torusBond (nBond Q hnk k hjn hM b') rfl) T₀')) (Pi.single (nBond Q hnk k hjn hM b) T₀') (hfar4 _)
  have hx3 := hcross (remD (k := k) c_u (Pi.single (torusBond (nBond Q hnk k hjn hM b) rfl) T₀')) (remD (k := k) c_u (Pi.single (torusBond (nBond Q hnk k hjn hM b') rfl) T₀')) (hfar4 _)
  rw [← hsym] at hx2
  -- the far terms of the torus
  have hb : ‖shiftPt n k j b.1.1 - cornerPt S n k‖ ≤ stepSide S n + sp S.L S.k j := by
    have h1 := shiftPt_dist (S := S) k j (r := ngR S n j) (y := b.1.1) (fun ν => by
      have := hbQ ν; simpa [lpt_apply, nq_apply] using this)
    rw [stepSide_eq_ngR S hjn]
    linarith [sp_pos' (S := S) j]
  have hsupp : ∀ (e : LBond (zoneT S Q univ j hj)) (cb : LBond (zoneT S Q univ j hj)),
      (Pi.single e T₀' : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) cb ≠ 0 → cb = e := fun e cb h => by
    by_contra hne; exact h (Pi.single_eq_of_ne hne _)
  have hexp1 : iteratedFDeriv ℂ 2 (fun B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG =>
      ∑ y : Site (nn (hS S) S.mT S.k j),
        ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (fun X => ¬ X ⊆ cube2 S n k),
          nearTerm c_u T.E X (levelPoint S j y) B) 0 = ∑ y : Site (nn (hS S) S.mT S.k j),
        ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (fun X => ¬ X ⊆ cube2 S n k),
          iteratedFDeriv ℂ 2 (nearTerm c_u T.E X (levelPoint S j y)) 0 := by
    rw [iteratedFDeriv_finsetSum_apply fun y _ => ContDiffAt.sum fun X hX => hcdT y X (Finset.mem_filter.1 hX).1]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact iteratedFDeriv_finsetSum_apply fun X hX => hcdT y X (Finset.mem_filter.1 hX).1
  have hexp2 : iteratedFDeriv ℂ 2 (fun B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG =>
      ∑ z ∈ Finset.univ.filter (fun z : Site (SequenceAverages.N0 S) => Blocks.InLat S.L j z ∧ z ∉ zBox S n k j),
        -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B))) 0 =
      ∑ z ∈ Finset.univ.filter (fun z : Site (SequenceAverages.N0 S) => Blocks.InLat S.L j z ∧ z ∉ zBox S n k j),
        iteratedFDeriv ℂ 2 (fun B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG =>
          -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B))) 0 :=
    iteratedFDeriv_finsetSum_apply fun z _ => hcdAct z
  have hFPb := hFP S Q hSL hSame hϱ hM hβd hj1 hj c_u hα₀ hα₁ hE₀ hκ T (fun X => ¬ X ⊆ cube2 S n k)
    (ngR S n j - 1) _ _ _ _ (hsupp (torusBond (nBond Q hnk k hjn hM b) rfl))
    (hsupp (torusBond (nBond Q hnk k hjn hM b') rfl)) (fun y X hX hF =>
      far_pair_geom S hnk k hjn hj ((mem_polDomains S hj _ X).1 hX).1 hF ((mem_polDomains S hj _ X).1 hX).2 hb)
  have hFAb := hFA S Q hSL hSame hϱ hM hβd hj1 hj c_u hα₀ hα₁ hα₀7 hα₁7 (h32 c₇ hc7m) hnk k hjn βj _ _ _ _
    (hsupp (torusBond (nBond Q hnk k hjn hM b) rfl)) (hsupp (torusBond (nBond Q hnk k hjn hM b') rfl)) hb
  have hP₀δ : 0 < P₀.δ := P₀.δ_pos
  rw [hv, hw] at hFPb hFAb
  -- the far pairs
  have hK5 : C₅ / min (min α₀ a₅) (min α₁ a₅) ≤ Cm / mn := by
    rw [min_eq_left hα₀5, min_eq_left hα₁5]
    exact div_le_div_of_nonneg_right hC5m hmn0.le
  have hD : Real.exp (-(min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 4) *
      (dist (torusBond (nBond Q hnk k hjn hM b) rfl).val.2.1 (torusBond (nBond Q hnk k hjn hM b') rfl).val.2.1 /
        sp S.L S.k j)) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (by positivity))
      (div_nonneg dist_nonneg (sp_pos' (S := S) j).le))
  have hFPb' : ‖∑ y : Site (nn (hS S) S.mT S.k j),
      ∑ X ∈ (polDomains S hj (levelPoint S j y)).filter (fun X => ¬ X ⊆ cube2 S n k),
        iteratedFDeriv ℂ 2 (nearTerm c_u T.E X (levelPoint S j y)) 0
          ![Pi.single (torusBond (nBond Q hnk k hjn hM b) rfl) T₀',
            Pi.single (torusBond (nBond Q hnk k hjn hM b') rfl) T₀']‖ ≤
      (Cm / mn) ^ 2 * Real.exp (3 / 2) * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
        (2 / (1 - Real.exp (-(min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4)))) ^ 4 * E₀ * 1 * (‖T₀'‖ * ‖T₀'‖) *
        (Real.exp (1 / 2) * Real.exp (-(min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 2) * (ngR S n j - 1))) := by
    refine hFPb.trans ?_
    gcongr ?_ * _ * _ * _ * _ * ?_ * _ * _
    exact pow_le_pow_left₀ (by positivity) hK5 2
  -- the far actions
  have hK7 : (C₇ / mn) ^ 2 ≤ (Cm / mn) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hC7m hmn0.le) 2
  have hc7' : 1600 * (c₇ * mn) ^ 2 ≤ 1600 * (cm * mn) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc7m hmn0.le) 2)
      (by norm_num)
  have hFAb' : ‖∑ z ∈ Finset.univ.filter (fun z : Site (SequenceAverages.N0 S) =>
        Blocks.InLat S.L j z ∧ z ∉ zBox S n k j),
      iteratedFDeriv ℂ 2 (fun B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG =>
        -(βj : ℂ) * actionW (hBase S.L j z) (zoneE c_u (dataL hG _ B))) 0
          ![Pi.single (torusBond (nBond Q hnk k hjn hM b) rfl) T₀',
            Pi.single (torusBond (nBond Q hnk k hjn hM b') rfl) T₀']‖ ≤
      |βj| * (Cm / mn) ^ 2 * (1600 * (cm * mn) ^ 2) * Real.exp (6 * (P₀.δ / 2)) *
        Real.exp (-(P₀.δ / 2) * (ngR S n j - 1)) * (2 / (1 - Real.exp (-(P₀.δ / 2 / 2 / 4)))) ^ 4 *
        (‖T₀'‖ * ‖T₀'‖) := by
    refine hFAb.trans ?_
    gcongr _ * ?_ * ?_ * _ * _ * _ * _
  -- the far part
  have hf : ‖iteratedFDeriv ℂ 2 (fFar n k c_u T.E βj) 0
      ![Pi.single (torusBond (nBond Q hnk k hjn hM b) rfl) T₀',
        Pi.single (torusBond (nBond Q hnk k hjn hM b') rfl) T₀']‖ ≤
      (Cm / mn) ^ 2 * Real.exp (3 / 2) * (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1)) *
        (2 / (1 - Real.exp (-(min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 4 / 4)))) ^ 4 * E₀ * 1 * (‖T₀'‖ * ‖T₀'‖) *
        (Real.exp (1 / 2) * Real.exp (-(min (P₀.δ / 2) ((S.L : ℝ) ^ S.mM)⁻¹ / 2) * (ngR S n j - 1))) +
      |βj| * (Cm / mn) ^ 2 * (1600 * (cm * mn) ^ 2) * Real.exp (6 * (P₀.δ / 2)) *
        Real.exp (-(P₀.δ / 2) * (ngR S n j - 1)) * (2 / (1 - Real.exp (-(P₀.δ / 2 / 2 / 4)))) ^ 4 *
        (‖T₀'‖ * ‖T₀'‖) := by
    rw [hFar_eq, iteratedFDeriv_add_apply hcdF1 hcdF2, add_apply, hexp1, hexp2]
    simp only [sum_apply]
    exact (norm_add_le _ _).trans (add_le_add hFPb' hFAb')
  -- the cross terms with the norms of the directions
  have hv'' : ‖(Pi.single (nBond Q hnk k hjn hM b') T₀' :
      LBond (zoneT S Q (cube0 S n k) j hj) → G.lieCSubmodule hG)‖ = ‖T₀'‖ := Pi.norm_single _
  have hpos : 0 ≤ (Cm / mn) ^ 2 * (∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ (|βj| * (1600 * (cm * mn) ^ 2)) i) *
      Real.exp (-(P₀.δ / 2) * ngR S n j) := by
    have : 0 ≤ ∑ i : NFIdx S hj n k, nfPhi (S := S) E₀ κ (|βj| * (1600 * (cm * mn) ^ 2)) i :=
      Finset.sum_nonneg fun i _ => by rcases i with i | i <;> simp only [nfPhi] <;> positivity
    positivity
  rw [hv''] at hx1
  rw [hv'] at hx2
  have hx1' := hx1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrv hT0) hpos)
  have hx2' := hx2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrw hT0) hpos)
  have hx3' := hx3.trans (mul_le_mul_of_nonneg_left (mul_le_mul hrv hrw (norm_nonneg _) (by positivity)) hpos)
  -- the identity at `T₀` and the division by `ntr T₀²`
  have hci' : ((N : ℂ) * m (nBond Q hnk k hjn hM b) (nBond Q hnk k hjn hM b') -
      ((N : ℂ) * P (torusBond (nBond Q hnk k hjn hM b) rfl) (torusBond (nBond Q hnk k hjn hM b') rfl) -
        (βj : ℂ) * Pa (torusBond (nBond Q hnk k hjn hM b) rfl) (torusBond (nBond Q hnk k hjn hM b') rfl))) *
      ntr (T₀ * T₀) = _ := hci
  rw [div_mul_eq_mul_div, le_div_iff₀ hntr0, ← norm_mul, hci']
  have hn3 := norm_add₃_le (a := fderiv ℂ (fderiv ℂ (Wsum (nfW c T.E βj))) 0
      (remD (k := k) c_u (Pi.single (torusBond (nBond Q hnk k hjn hM b) rfl) T₀'))
      (Pi.single (nBond Q hnk k hjn hM b') T₀'))
    (b := fderiv ℂ (fderiv ℂ (Wsum (nfW c T.E βj))) 0 (Pi.single (nBond Q hnk k hjn hM b) T₀')
      (remD (k := k) c_u (Pi.single (torusBond (nBond Q hnk k hjn hM b') rfl) T₀')))
    (c := fderiv ℂ (fderiv ℂ (Wsum (nfW c T.E βj))) 0
      (remD (k := k) c_u (Pi.single (torusBond (nBond Q hnk k hjn hM b) rfl) T₀'))
      (remD (k := k) c_u (Pi.single (torusBond (nBond Q hnk k hjn hM b') rfl) T₀')))
  have hsub := norm_sub_le (-(fderiv ℂ (fderiv ℂ (Wsum (nfW c T.E βj))) 0
      (remD (k := k) c_u (Pi.single (torusBond (nBond Q hnk k hjn hM b) rfl) T₀'))
      (Pi.single (nBond Q hnk k hjn hM b') T₀') +
    fderiv ℂ (fderiv ℂ (Wsum (nfW c T.E βj))) 0 (Pi.single (nBond Q hnk k hjn hM b) T₀')
      (remD (k := k) c_u (Pi.single (torusBond (nBond Q hnk k hjn hM b') rfl) T₀')) +
    fderiv ℂ (fderiv ℂ (Wsum (nfW c T.E βj))) 0
      (remD (k := k) c_u (Pi.single (torusBond (nBond Q hnk k hjn hM b) rfl) T₀'))
      (remD (k := k) c_u (Pi.single (torusBond (nBond Q hnk k hjn hM b') rfl) T₀'))))
    (iteratedFDeriv ℂ 2 (fFar n k c_u T.E βj) 0
      ![Pi.single (torusBond (nBond Q hnk k hjn hM b) rfl) T₀',
        Pi.single (torusBond (nBond Q hnk k hjn hM b') rfl) T₀'])
  rw [norm_neg] at hsub
  generalize (2 ^ 8 * (2 ^ (6 * 2 ^ 10) + 1) : ℝ) = Bd at hf ⊢
  linear_combination hsub + hn3 + hx1' + hx2' + hx3' + hf

end RetainedSmallField
end CoreLean

end
