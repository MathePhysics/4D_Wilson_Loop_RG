module

public import CoreLean.NearPartLocal
public import CoreLean.NCPoly
public import CoreLean.NearPartPrep
public import CoreLean.NearFunction
public import CoreLean.NearPartPoint
public import CoreLean.NearPartDataBounds

@[expose] public section

/-! # `lem:near-part-space`

BALABAN_CORE.tex (`959793639893`), `lem:near-part-space` and its proof, with the repair of FINDINGS F590: the number
`C_nc` of `lem:near-cancellation` is used at the rate `δ` of `lem:near-function`, `1/δ ⩽ DM`, and `C_nc ⩽ Aδ^{−32}`
(`ncC_le`), so that the exponent is `p_ns = 2p_nf + 39` in the place of `2p_nf + 7`.

The statement is that of the core in the setting of `lem:near-function` (`near_function_hyp`, with the same
parameters of `prop:polarisation`), for a Hölder exponent `β ∈ (0, 1]` fixed before the numbers (the core's `β_d`):
for `𝐀₀` with `eq:near-field` (the number `α₂`), `δ𝐀` with `eq:near-field` (the number `α'₂ ⩽ α₂`) vanishing at the bonds
whose first ends are at an `ℓ^∞`-distance of more than `(2/3)Ma_n` from `y_□`, and a gauge field `𝔥` with the bounds
`eq:cube-gauge` on `□^{∼4}` and `‖𝔥‖_{∞,*} ⩽ γ` (`γ = C₁₇M(1 + 2b)α'₀` at the gauge of `prop:cube-gauge`, so that
`α_* = α₂ + γ` is the core's `α₂ + Mα'₀` up to the factor `2C₁₇` absorbed in `C_ns`), and `C_nsα_* ⩽ 1`,
`C_ns(a_j/a_n)α_* ⩽ min{α₀, α₁}`: for every `t ∈ [0, 1]` the data `B(t) = B(t𝐀₀)` and `δB(t) = DB(t𝐀₀)[δ𝐀]` have values
in `𝔤^c`, `Φ_□` is holomorphic at `B(t)`, and `|DΦ_□(B(t))[δB(t)]|` and `|N_□| = |∫₀¹DΦ_□(B(t))[δB(t)] dt|` are at most
`C_ns(1 + C₂₀/m)⁶M^{p_ns}E₀α'₂(a_j/a_n)^β`.

The conditions of `def:block-size` which the proof uses (`δ₆M ⩾ 1`, `δ_acM ⩾ 1`, and `δ_pM ⩾ 1` for the rate of
`prop:polarisation`) are the one hypothesis `C_ns ⩽ M`. The numbers `a₆` and `C₂₀` are those of `lem:near-function`,
`a₆` decreased and `C₂₀` increased so that `c₂₀a₆ ⩽ 1` and `C₂₀c₂₀ ⩾ 1` (the core's `1/r ⩽ K₀`, "since `C_Φ ⩾ 1`"). -/

open Set
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet RetainedNear VanishingMoments NearCancellationR

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `C_nc ⩾ 0`. -/
lemma ncC_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ ncC δ := by
  have hw : 0 ≤ weightedC δ := by unfold weightedC; positivity
  have h1 : 0 ≤ Mc1 δ := Finset.sum_nonneg fun j _ => momC_nonneg δ _
  have h2 : 0 ≤ Mc2 δ := Finset.sum_nonneg fun j _ => momC_nonneg δ _
  have hm := momC_nonneg δ 0
  have hm2 := momC_nonneg (2 * δ) 0
  have hp2 : 0 ≤ momP δ 2 := by unfold momP; positivity
  have hp3 : 0 ≤ momP δ 3 := by unfold momP; positivity
  have hq : 0 ≤ qd δ := zero_le_one.trans (qd_ge_one hδ)
  unfold ncC
  positivity

/-- `Rh = M`: `R = Ma_n/a_j` in the units of `a_j`. -/
lemma ngR_mul_ratio (S : SeqDom) {n j : ℕ} (hjn : j ≤ n) :
    ngR S n j * (sp S.L S.k j / sp S.L S.k n) = (S.L : ℝ) ^ S.mM := by
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have ha := a0_pos S
  rw [WalkFamilies.sp_eq_a0, WalkFamilies.sp_eq_a0]
  unfold ngR
  have e : (S.L : ℝ) ^ n = (S.L : ℝ) ^ (n - j) * (S.L : ℝ) ^ j := by rw [← pow_add, Nat.sub_add_cancel hjn]
  rw [e, pow_add]
  field_simp

open Classical in
/-- **`lem:near-part-space`** (see the module documentation). -/
theorem near_part_space (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p) (hδp : 0 < δp)
    (hCt : 0 < Ct) (hCs : 1 ≤ Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (Cns : ℝ) (pns : ℕ) (a₆ C₂₀ : ℝ), 0 < Cns ∧ 0 < a₆ ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
    2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n)
      (c : ZoneChart S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
      (c_u : ZoneChart S Q univ j (hjn.trans (Nat.le_of_succ_le hn))),
      Cns ≤ (S.L : ℝ) ^ S.mM →
    ∀ (_ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT),
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → 0 < E₀ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      C₂₀ * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ) (βj ℓr : ℝ),
      Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q (hjn.trans (Nat.le_of_succ_le hn)) c_u T βj ℓr →
      32 * (ngR S n j * sp S.L S.k j) ≤ ℓr →
    ∀ (h A₀ δA : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A₀ μ x ∈ G.lieC) → (∀ μ x, δA μ x ∈ G.lieC) →
      (∀ μ x, h μ x ∈ G.lieC) →
    ∀ {α₂ α₂' γ : ℝ}, 0 < α₂' → α₂' ≤ α₂ → 0 ≤ γ →
      -- `eq:near-field` for `𝐀₀` and `δ𝐀`
      sp S.L S.k n * sup1On S (cube0 S n k) A₀ ≤ α₂ →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) A₀ ≤ α₂ →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β A₀ ≤ α₂ →
      sp S.L S.k n * sup1On S (cube0 S n k) δA ≤ α₂' →
      sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) δA ≤ α₂' →
      sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) β δA ≤ α₂' →
      -- `eq:cube-gauge` on `□^{∼4}` and `‖𝔥‖_{∞,*}`
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) h ≤ γ →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) h ≤ γ →
      sp S.L S.k (n + 1) ^ 2 * holderGradOn S (cube4 S n k) (n + 1) (fun _ _ => 1) β h ≤ γ →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) h ≤ γ →
      -- the support of `δ𝐀`
      (∀ μ x, 2 / 3 * stepSide S n < ‖S.ef x - cornerPt S n k‖ → δA μ x = 0) →
      Cns * (α₂ + γ) ≤ 1 → Cns * (sp S.L S.k j / sp S.L S.k n) * (α₂ + γ) ≤ min α₀ α₁ →
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 →
        (∀ cb : LBond (nearT S Q n k j (hjn.trans (Nat.le_of_succ_le hn))), nearB Q n k j (hjn.trans (Nat.le_of_succ_le hn)) h ((t : ℂ) • A₀) cb ∈ G.lieC) ∧
        (∀ cb : LBond (nearT S Q n k j (hjn.trans (Nat.le_of_succ_le hn))), fderiv ℂ (nearB Q n k j (hjn.trans (Nat.le_of_succ_le hn)) h) ((t : ℂ) • A₀) δA cb ∈ G.lieC) ∧
        AnalyticAt ℂ (nearFunction c T.E ((N : ℝ) * βj))
          (liftGc hG (nearB Q n k j (hjn.trans (Nat.le_of_succ_le hn)) h ((t : ℂ) • A₀))) ∧
        ‖fderiv ℂ (nearFunction c T.E ((N : ℝ) * βj))
            (liftGc hG (nearB Q n k j (hjn.trans (Nat.le_of_succ_le hn)) h ((t : ℂ) • A₀)))
            (liftGc hG (fderiv ℂ (nearB Q n k j (hjn.trans (Nat.le_of_succ_le hn)) h) ((t : ℂ) • A₀) δA))‖ ≤
          Cns * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((S.L : ℝ) ^ S.mM) ^ pns * E₀ * α₂' *
            (sp S.L S.k j / sp S.L S.k n) ^ β) ∧
      ‖∫ t in (0 : ℝ)..1, fderiv ℂ (nearFunction c T.E ((N : ℝ) * βj))
          (liftGc hG (nearB Q n k j (hjn.trans (Nat.le_of_succ_le hn)) h ((t : ℂ) • A₀)))
          (liftGc hG (fderiv ℂ (nearB Q n k j (hjn.trans (Nat.le_of_succ_le hn)) h) ((t : ℂ) • A₀) δA))‖ ≤
        Cns * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((S.L : ℝ) ^ S.mM) ^ pns * E₀ * α₂' *
          (sp S.L S.k j / sp S.L S.k n) ^ β := by
  classical
  obtain ⟨Cnf, pnf, a₆, c₂₀, C₂₀, δac, hCnf, ha₆, hc₂₀, hC₂₀, hδac, hNF⟩ :=
    near_function_hyp G hG hGc hconn R₀ P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol
  obtain ⟨A, hA, hAle⟩ := ncC_le
  have hh₀ : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cd, Cd, hcd, hCd, hND⟩ := near_part_data G hG hGc (hS R₀) hh₀ β hβ0.le (by linarith)
  obtain ⟨c₀, Ks, hc₀, hKs, hSZ⟩ := nearB_sizes G hG hGc (hS R₀) hh₀ β
  have hP₀δ : 0 < P₀.δ := P₀.δ_pos
  obtain ⟨δ₆, hδ₆d⟩ : ∃ x : ℝ, x = P₀.δ / 2 := ⟨_, rfl⟩
  have hδ₆ : 0 < δ₆ := by rw [hδ₆d]; positivity
  obtain ⟨Cdε, hCdεd⟩ : ∃ x : ℝ, x = P₀.C_d * (P₀.aV1' / P₀.C_d') := ⟨_, rfl⟩
  have hCdε : 0 < Cdε := by
    rw [hCdεd]; exact mul_pos (zero_lt_one.trans_le P₀.one_le_C_d) (div_pos P₀.aV1'_pos P₀.C_d'_pos)
  obtain ⟨D, hDd⟩ : ∃ x : ℝ, x = 576 + 64 / δp + 1 / δac := ⟨_, rfl⟩
  have hD : 0 ≤ D := by rw [hDd]; positivity
  obtain ⟨Cfin, hCfind⟩ : ∃ x : ℝ, x = Cd * (41 * 2 ^ 24 * (A * D ^ 32 * Cnf * (1 + (2 * Cnf + 1) * (24 * 32768 ^ 4)) +
      Cnf)) + Cd * (2 ^ 13 * Cnf) + 4 * Real.exp (4 * δ₆) * Ks * Cnf := ⟨_, rfl⟩
  have hCfin : 0 ≤ Cfin := by rw [hCfind]; positivity
  obtain ⟨Cns, hCnsd⟩ : ∃ x : ℝ, x = 1 + Cfin + 1 / cd + 1 / c₀ + Cd + 2 * Cd / c₂₀ + Ks / (Cdε / 4) + Ks +
      8 / δ₆ + 8 / δp + 512 / δac := ⟨_, rfl⟩
  have hge : ∀ x : ℝ, 0 ≤ x → (x = Cfin ∨ x = 1 / cd ∨ x = 1 / c₀ ∨ x = Cd ∨ x = 2 * Cd / c₂₀ ∨
      x = Ks / (Cdε / 4) ∨ x = Ks ∨ x = 8 / δ₆ ∨ x = 8 / δp ∨ x = 512 / δac ∨ x = 1) → x ≤ Cns := by
    intro x _ hx
    have p1 : 0 ≤ 1 / cd := by positivity
    have p2 : 0 ≤ 1 / c₀ := by positivity
    have p3 : 0 ≤ 2 * Cd / c₂₀ := by positivity
    have p4 : 0 ≤ Ks / (Cdε / 4) := by positivity
    have p5 : 0 ≤ 8 / δ₆ := by positivity
    have p6 : 0 ≤ 8 / δp := by positivity
    have p7 : 0 ≤ 512 / δac := by positivity
    rw [hCnsd]
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  have hCns1 : 1 ≤ Cns := hge 1 zero_le_one (by simp)
  refine ⟨Cns, 2 * pnf + 39, min a₆ (1 / c₂₀), max C₂₀ (1 / c₂₀), by linarith, lt_min ha₆ (by positivity),
    lt_max_of_lt_left hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n hn k j hj1 hjn c c_u hCnsM hℓ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hE₀ hκ hC20 T βj ℓr
    hRef hℓr h A₀ δA hA₀l hδl hhl α₂ α₂' γ hα₂' hα₂'α₂ hγ hA1 hA2 hA3 hd1 hd2 hd3 hh1 hh2 hh3 hland hδA hs1 hs2
  have hnk : n ≤ S.k := by omega
  have hj : j ≤ S.k := hjn.trans hnk
  obtain ⟨M, hMd⟩ : ∃ x : ℝ, x = (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  rw [← hMd] at hCnsM hC20 ⊢
  have hM1 : 1 ≤ M := hCns1.trans hCnsM
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  -- `δ₆M ⩾ 1` and the rates
  have h8δ₆ : 8 / δ₆ ≤ M := (hge _ (by positivity) (by simp)).trans hCnsM
  have h8δp : 8 / δp ≤ M := (hge _ (by positivity) (by simp)).trans hCnsM
  have h512 : 512 / δac ≤ M := (hge _ (by positivity) (by simp)).trans hCnsM
  have hδ₆M : 1 ≤ δ₆ * M := by
    rw [div_le_iff₀ hδ₆] at h8δ₆; nlinarith only [h8δ₆]
  have hδM₀ : 1 ≤ P₀.δ / 2 * M := by rw [← hδ₆d]; exact hδ₆M
  -- the constants of `Q`
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have e_Cd : Q.P.C_d = P₀.C_d := hSame.2.2.2.2.2.2.1
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  have hR₂2 : 2 ≤ Q.P.R₂ := by
    rw [e_R₂]; exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) hR₂)
  have hSh : hS S = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  obtain ⟨-, -, -, -, -, hmT, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  have hCdQ : Q.P.C_d * cubeEps S Q = Cdε := by rw [hCdεd]; unfold cubeEps; rw [e_Cd, e_aV1', e_Cd']
  -- `lem:near-function`
  obtain ⟨mm, hmmd⟩ : ∃ x : ℝ, x = min α₀ α₁ := ⟨_, rfl⟩
  rw [← hmmd] at hs2 hC20 ⊢
  have hmm : 0 < mm := by rw [hmmd]; exact lt_min hα₀ hα₁
  have hα₀6 : α₀ ≤ a₆ := hα₀a.trans (min_le_left _ _)
  have hα₁6 : α₁ ≤ a₆ := hα₁a.trans (min_le_left _ _)
  have hmc : mm ≤ 1 / c₂₀ := by
    rw [hmmd]; exact (min_le_left _ _).trans (hα₀a.trans (min_le_right _ _))
  obtain ⟨hNC, hIVc⟩ := hNF S Q hSL hSame hϱ hM hβd hn k hj1 hjn c c_u (by rw [← hMd]; exact hδM₀) hℓ hα₀ hα₁ hα₀6 hα₁6
    hE₀ hκ T βj ℓr hRef hℓr
  have hC20' : C₂₀ * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ := by
    rw [← hMd, ← hmmd]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le).trans hC20
  have hIV := hIVc hC20'
  rw [← hMd, ← hmmd] at hNC hIV
  -- the numbers of `lem:near-cancellation`
  have hr1 : c₂₀ * mm ≤ 1 := by
    calc c₂₀ * mm ≤ c₂₀ * (1 / c₂₀) := mul_le_mul_of_nonneg_left hmc hc₂₀.le
      _ = 1 := by field_simp
  have hCΦ1 : 1 ≤ max C₂₀ (1 / c₂₀) * c₂₀ := by
    calc (1 : ℝ) = 1 / c₂₀ * c₂₀ := by field_simp
      _ ≤ max C₂₀ (1 / c₂₀) * c₂₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hc₂₀.le
  have hΦ0 : 0 ≤ Cnf * M ^ pnf * E₀ := by positivity
  have hϑ0 : 0 ≤ Cnf * M ^ pnf * (Real.exp (-(1 / (16 * (sp S.L S.k j / sp S.L S.k n)))) +
      Real.exp (-(nfRate (P₀.δ / 2) δp δac M * ℓr / (8 * sp S.L S.k j)))) := by positivity
  have hNC' := hNC.mono_CΦ (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_left C₂₀ (1 / c₂₀)) hc₂₀.le) hΦ0 hϑ0
  -- the rate
  rw [← hδ₆d] at hNC' hIV hϑ0
  obtain ⟨δ, hδd⟩ : ∃ x : ℝ, x = nfRate δ₆ δp δac M := ⟨_, rfl⟩
  rw [← hδd] at hNC' hϑ0
  have hδ0 : 0 < δ := by rw [hδd]; exact nfRate_pos hδ₆ hδp hδac hM0
  have hδ1 : δ ≤ 1 := by
    rw [hδd]; refine (nfRate_leM _ _ _ _).trans ?_
    rw [div_le_one (by positivity)]; linarith only [hM1]
  have hδ₆δ : δ ≤ δ₆ / 64 := by rw [hδd]; exact nfRate_le₆ _ _ _ _
  have hδinv : 1 / δ ≤ D * M := by rw [hδd, hDd]; exact inv_nfRate_le hδ₆ hδp hδac hM1 hδ₆M
  have hδM : 1 / 512 ≤ δ * M := by
    rw [hδd]; unfold nfRate
    have a1 : 1 / 512 ≤ δ₆ / 64 * M := by
      rw [div_le_iff₀ hδ₆] at h8δ₆; nlinarith only [h8δ₆]
    have a2 : 1 / 512 ≤ δp / 64 * M := by
      rw [div_le_iff₀ hδp] at h8δp; nlinarith only [h8δp]
    have a3 : 1 / 512 ≤ 1 / (512 * M) * M := by rw [show 1 / (512 * M) * M = 1 / 512 by field_simp]
    have a4 : 1 / 512 ≤ δac * M := by
      rw [div_le_iff₀ hδac] at h512; nlinarith only [h512]
    rcases min_choice (min (δ₆ / 64) (δp / 64)) (min (1 / (512 * M)) δac) with e | e <;> rw [e]
    · rcases min_choice (δ₆ / 64) (δp / 64) with e' | e' <;> rw [e'] <;> assumption
    · rcases min_choice (1 / (512 * M)) δac with e' | e' <;> rw [e'] <;> assumption
  -- `lem:jet-cancellation`
  obtain ⟨Cnc, hCnce, -, hJ⟩ := retained_jet_cancellation.{0, 0} hδ0 hδ1
  have hCnc0 : 0 ≤ Cnc := by rw [hCnce]; exact ncC_nonneg hδ0
  have hCnc : Cnc ≤ A * (D * M) ^ 32 := by
    rw [hCnce]
    refine (hAle δ hδ0 hδ1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hδinv 32) hA.le)
  -- `h = a_j/a_n` and `Rh = M`
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  obtain ⟨hr, hrd⟩ : ∃ x : ℝ, x = sp S.L S.k j / sp S.L S.k n := ⟨_, rfl⟩
  rw [← hrd] at hs2 hϑ0 hNC' ⊢
  have hhr0 : 0 < hr := by rw [hrd]; positivity
  have hhr1 : hr ≤ 1 := by rw [hrd, div_le_one hspn]; exact sp_mono (S := S) hjn
  have hRh : ngR S n j * hr = M := by rw [hrd, hMd]; exact ngR_mul_ratio S hjn
  have hR0 : 0 < ngR S n j := by linarith only [ngR_ge_one S n j]
  -- the exponentials
  have hEδ : ∀ y : ℝ, 1 / 32768 / hr ≤ y → Real.exp (-y) ≤ Real.exp (-(1 / 32768 / hr)) := fun y hy =>
    Real.exp_le_exp.2 (by linarith only [hy])
  have hδR : 1 / 512 / hr ≤ δ * ngR S n j := by
    rw [div_le_iff₀ hhr0]
    calc 1 / 512 ≤ δ * M := hδM
      _ = δ * ngR S n j * hr := by rw [← hRh]; ring
  have he₁ : Real.exp (-δ * ngR S n j / 64) ≤ Real.exp (-(1 / 32768 / hr)) := by
    rw [show -δ * ngR S n j / 64 = -(δ * ngR S n j / 64) by ring]
    refine hEδ _ ?_
    have e : 1 / 32768 / hr = (1 / 512 / hr) / 64 := by ring
    rw [e]; linarith only [hδR]
  have hϑ : Cnf * M ^ pnf * (Real.exp (-(1 / (16 * hr))) + Real.exp (-(δ * ℓr / (8 * sp S.L S.k j)))) ≤
      2 * Cnf * M ^ pnf * Real.exp (-(1 / 32768 / hr)) := by
    have x1 : Real.exp (-(1 / (16 * hr))) ≤ Real.exp (-(1 / 32768 / hr)) := hEδ _ (by
      rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (by linarith only [hhr0]))
    have x2 : Real.exp (-(δ * ℓr / (8 * sp S.L S.k j))) ≤ Real.exp (-(1 / 32768 / hr)) := hEδ _ (by
      have hℓ' : 32 * (ngR S n j * sp S.L S.k j) * δ ≤ ℓr * δ := mul_le_mul_of_nonneg_right hℓr hδ0.le
      rw [le_div_iff₀ (by positivity)]
      have : 1 / 32768 / hr * (8 * sp S.L S.k j) ≤ 4 * (δ * ngR S n j) * sp S.L S.k j := by
        have e : 1 / 32768 / hr * (8 * sp S.L S.k j) = (1 / 512 / hr) * (sp S.L S.k j / 8) := by ring
        rw [e]
        have hm := mul_le_mul_of_nonneg_right hδR hspj.le
        have hX0 : 0 ≤ 1 / 512 / hr * sp S.L S.k j := by positivity
        have hY0 : 0 ≤ δ * ngR S n j * sp S.L S.k j := by positivity
        linarith only [hm, hX0, hY0]
      have hℓδ0 : 0 ≤ ℓr * δ := by
        have : 0 ≤ 32 * (ngR S n j * sp S.L S.k j) * δ := by positivity
        linarith only [this, hℓ']
      linarith only [this, hℓ', hℓδ0])
    have hc : 0 ≤ Cnf * M ^ pnf := by positivity
    linarith only [mul_le_mul_of_nonneg_left (add_le_add x1 x2) hc]
  -- the conclusion at one point
  have hα₂ : 0 < α₂ := hα₂'.trans_le hα₂'α₂
  have hsmall : ∀ x : ℝ, 0 < x → x ≤ Cns → x * (α₂ + γ) ≤ 1 := fun x hx hxC => by
    calc x * (α₂ + γ) ≤ Cns * (α₂ + γ) := mul_le_mul_of_nonneg_right hxC (by positivity)
      _ ≤ 1 := hs1
  have hcd' : α₂ + γ ≤ cd := by
    have := hsmall (1 / cd) (by positivity) (hge _ (by positivity) (by simp))
    rwa [one_div_mul_eq_div, div_le_one hcd] at this
  have hc₀' : α₂ + γ ≤ c₀ := by
    have := hsmall (1 / c₀) (by positivity) (hge _ (by positivity) (by simp))
    rwa [one_div_mul_eq_div, div_le_one hc₀] at this
  have hCds : Cd * (α₂ + γ) ≤ 1 := hsmall Cd hCd (hge _ hCd.le (by simp))
  have hKss : Ks * (α₂ + γ) ≤ 1 := by
    rcases hKs.lt_or_eq with hK | hK
    · exact hsmall Ks hK (hge _ hKs (by simp))
    · rw [← hK, zero_mul]; norm_num
  have hρ : 0 < Q.P.C_d * cubeEps S Q / 4 := by rw [hCdQ]; positivity
  have hKsρ : Ks * (α₂ + γ) ≤ Q.P.C_d * cubeEps S Q / 4 := by
    rw [hCdQ]
    have h1 : Ks / (Cdε / 4) * (α₂ + γ) ≤ 1 := by
      rcases (show 0 ≤ Ks / (Cdε / 4) by positivity).lt_or_eq with hK | hK
      · exact hsmall _ hK (hge _ hK.le (by simp))
      · rw [← hK, zero_mul]; norm_num
    have e : Ks * (α₂ + γ) = Cdε / 4 * (Ks / (Cdε / 4) * (α₂ + γ)) := by field_simp
    rw [e]
    calc Cdε / 4 * (Ks / (Cdε / 4) * (α₂ + γ)) ≤ Cdε / 4 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Cdε / 4 := mul_one _
  have hhα : hr * (Cd * (α₂ + γ)) ≤ c₂₀ * mm / 2 := by
    have h1 : 2 * Cd / c₂₀ ≤ Cns := hge _ (by positivity) (by simp)
    have h2 : 0 ≤ hr * (α₂ + γ) := by positivity
    have h3 : 2 * Cd / c₂₀ * (hr * (α₂ + γ)) ≤ mm := by
      calc 2 * Cd / c₂₀ * (hr * (α₂ + γ)) ≤ Cns * (hr * (α₂ + γ)) := mul_le_mul_of_nonneg_right h1 h2
        _ = Cns * hr * (α₂ + γ) := by ring
        _ ≤ mm := hs2
    have e : hr * (Cd * (α₂ + γ)) = c₂₀ / 2 * (2 * Cd / c₂₀ * (hr * (α₂ + γ))) := by field_simp
    rw [e]
    calc c₂₀ / 2 * (2 * Cd / c₂₀ * (hr * (α₂ + γ))) ≤ c₂₀ / 2 * mm := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = c₂₀ * mm / 2 := by ring
  have hpoint : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      (∀ cb, nearB Q n k j hj h ((t : ℂ) • A₀) cb ∈ G.lieC) ∧
      (∀ cb, fderiv ℂ (nearB Q n k j hj h) ((t : ℂ) • A₀) δA cb ∈ G.lieC) ∧
      AnalyticAt ℂ (nearFunction c T.E ((N : ℝ) * βj)) (liftGc hG (nearB Q n k j hj h ((t : ℂ) • A₀))) ∧
      ‖fderiv ℂ (nearFunction c T.E ((N : ℝ) * βj)) (liftGc hG (nearB Q n k j hj h ((t : ℂ) • A₀)))
          (liftGc hG (fderiv ℂ (nearB Q n k j hj h) ((t : ℂ) • A₀) δA))‖ ≤
        Cns * (1 + max C₂₀ (1 / c₂₀) / mm) ^ 6 * M ^ (2 * pnf + 39) * E₀ * α₂' * hr ^ β := fun t ht0 ht1 => by
    obtain ⟨f1, f2, f3, fl⟩ := scaled_field S hG (cube0 S n k) n β A₀ hα₂.le hA1 hA2 hA3 hA₀l ht0 ht1
    obtain ⟨hBQ, hdQ⟩ := hND S Q hSh hR₂2 hM hϱ hmT n hn k j hj1 hjn hℓ h ((t : ℂ) • A₀) δA fl hδl hhl hγ hα₂'
      hα₂'α₂ hcd' f1 f2 f3 hd1 hd2 hd3 hh1 hh2 hh3 hland
    obtain ⟨-, hmB, hnB, hmD, hnD⟩ := hSZ S Q hSh hR₂2 hM hϱ hmT n hn k j hj hjn h ((t : ℂ) • A₀) δA fl hδl hhl hγ
      hα₂' hα₂'α₂ hc₀' f1 f2 f3 hd1 hd2 hd3 hland
    have hvan : ∀ b : BondQ nq (ngR S n j), lpt b.1.1 ∉ RetainedNear.cube nq (ngR S n j) →
        restrQ (nearGraph (k := k) Q hnk hjn hM hℓ) (liftGc hG (fderiv ℂ (nearB Q n k j hj h) ((t : ℂ) • A₀) δA))
          ((nearGraph (k := k) Q hnk hjn hM hℓ).bond b) = 0 := fun b hb =>
      restrQ_zero Q hnk k hjn hM hℓ _ b (deltaB_far Q hnk k hj1 hjn hM hℓ hmT h _ δA hδA b hb)
    rw [← hrd] at hBQ hdQ
    obtain ⟨hanB, hbd⟩ := near_part_t Q hnk k hjn hM hℓ (nfW c T.E ((N : ℝ) * βj))
      (nfPhi E₀ κ (Cnf * M ^ 10 * E₀)) pnf (c₂₀ := c₂₀) (mm := mm) (C₂₀ := C₂₀) (C₂₀' := max C₂₀ (1 / c₂₀))
      (ρ := Q.P.C_d * cubeEps S Q / 4) (δ₆ := δ₆) (β := β) (Cd := Cd) (Ks := Ks) (Cnf := Cnf) (A := A) (D := D)
      (E₀ := E₀) (M := M) (h := hr) (α₂ := α₂) (α₂' := α₂') (γ := γ)
      hNC' hJ hIV rfl rfl hc₂₀ hmm hr1 hCΦ1 hC₂₀ (le_max_left _ _) hρ hδ₆ hδ0 hδ₆δ hM1 hRh hhr0 hhr1 hδ₆M hCnc0 hCnc hA.le
      rfl hCnf hE₀ hϑ0 hϑ he₁ hβ0 hβ1 hCd hKs _ _ hBQ hdQ hvan
      ((norm_liftGc_le _ hmB).trans hnB) ((norm_liftGc_le _ hmD).trans hnD) hα₂' hα₂'α₂ hγ hCds hKss hKsρ hhα
    refine ⟨hmB, hmD, hanB, hbd.trans ?_⟩
    have hw : 0 ≤ (1 + max C₂₀ (1 / c₂₀) / mm) ^ 6 * M ^ (2 * pnf + 39) * E₀ * α₂' * hr ^ β := by
      have := Real.rpow_nonneg hhr0.le β
      have : 0 ≤ max C₂₀ (1 / c₂₀) / mm := by positivity
      positivity
    have hC := hge Cfin hCfin (by simp)
    rw [← hCfind]
    calc Cfin * (1 + max C₂₀ (1 / c₂₀) / mm) ^ 6 * M ^ (2 * pnf + 39) * E₀ * α₂' * hr ^ β
        = Cfin * ((1 + max C₂₀ (1 / c₂₀) / mm) ^ 6 * M ^ (2 * pnf + 39) * E₀ * α₂' * hr ^ β) := by ring
      _ ≤ Cns * ((1 + max C₂₀ (1 / c₂₀) / mm) ^ 6 * M ^ (2 * pnf + 39) * E₀ * α₂' * hr ^ β) :=
          mul_le_mul_of_nonneg_right hC hw
      _ = _ := by ring
  refine ⟨hpoint, ?_⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Cns * (1 + max C₂₀ (1 / c₂₀) / mm) ^ 6 * M ^ (2 * pnf + 39) * E₀ * α₂' * hr ^ β)
    fun t ht => ?_).trans (le_of_eq ?_)
  · rw [Set.uIoc_of_le zero_le_one] at ht
    exact (hpoint t ht.1.le ht.2).2.2.2
  · rw [sub_zero, abs_one, mul_one]

end RetainedSmallField
end CoreLean

end
