module

public import CoreLean.RetainedUnitBondFixed
public import CoreLean.RelativeAverageG
public import CoreLean.QLie

@[expose] public section

/-!
# `lem:unit-average-bond`(iv): the values in `𝔤`

BALABAN_CORE.tex (`1936e8b411ec`, line 7572). The proof follows the repaired proof of (iv) (F555): the average of a
gauge field lies in `G`, and the quotient `M(e^{itB}V)(c)M(V)(c)⁻¹` lies within `r_G` of `id`, so that its logarithm
lies in `i𝔤` (`lem:logarithm`(ii)). Here the radius `r_M = r_G/(16L)` of `lem:average-domain` gives the quotient within
`r_G` directly, from the bounds which are linear in the size of the forms.

* `avgM_W2_lin`, `quot_W2_lin`: for `σ = L(‖A'‖ + ‖B‖) ≤ 1/128` the loops of `e^{iB}e^{iA'}` are within `7σ` of `id`, the
  average within `12σ`, and the quotient within `27σ`.
* `W2_isG`, `avgM_W2_mem`, `Gfun_mem_lie`: for `A'`, `B` with values in `𝔤` the configuration has values in `G`, its
  average lies in `G`, and `G(A', B) ∈ 𝔤` once `27σ ≤ r_G`.
-/

open Matrix NormedSpace Metric Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open LatticePaths LatticeKappa RegularAverages BlockPaths AverageHolo MeanTransports AxialReference
  RelativeAverage StraightExtension

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n] {h : ℕ}

/-! ### Bounds linear in the size of the forms -/

/-- **The loops and the average of `e^{iB}e^{iA'}`**: for `σ = L(‖A'‖ + ‖B‖) ≤ 1/128`, the loops are within `7σ` of
`id` and `‖M(e^{iB}e^{iA'})(c) - id‖ ≤ 12σ`. -/
theorem avgM_W2_lin (y : Site n) (μ : Fin 4) (A' B : Form1 N n)
    (hs : ((2 * h + 1 : ℕ) : ℝ) * (‖A'‖ + ‖B‖) ≤ 1 / 128) :
    (∀ x Γ Γ', ‖(((W2 A' B).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1)
      (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ ≤ 7 * (((2 * h + 1 : ℕ) : ℝ) * (‖A'‖ + ‖B‖))) ∧
    ‖((avgM (W2 A' B) y μ h : GLN) : Mat) - 1‖ ≤ 12 * (((2 * h + 1 : ℕ) : ℝ) * (‖A'‖ + ‖B‖)) := by
  set s := ‖A'‖ + ‖B‖
  have hs0 : 0 ≤ s := by positivity
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hL1 : (1 : ℝ) ≤ Lr := by simp only [Lr]; exact_mod_cast (by omega : 1 ≤ 2 * h + 1)
  set σ := Lr * s with hσdef
  have hσ0 : 0 ≤ σ := by positivity
  -- the loops
  have hloop : ∀ x Γ Γ', ‖(((W2 A' B).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1)
      (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ ≤ 7 * σ := by
    intro x Γ Γ'
    have hlen := length_lpath (n := n) y μ (offP h) (ordG h) (offP_inM h) (ordG_perm h) x Γ Γ'
    set ℓ : ℝ := ((lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h) (ordG h) x Γ
        Γ').length : ℝ)
    have hl : ℓ * s ≤ 6 * σ := by
      have : ℓ ≤ 6 * Lr := by simp only [ℓ, Lr]; exact_mod_cast hlen
      nlinarith
    refine (W2_hol_sub_one A' B _).trans ?_
    have h0 : 0 ≤ ℓ * s := by positivity
    have := exp_small_bound h0 (by linarith)
    have h2 : (ℓ * s) ^ 2 ≤ (6 * σ) ^ 2 := pow_le_pow_left₀ h0 hl 2
    nlinarith
  -- the logarithms of the loops and the exponent
  have hlog : ∀ x Γ Γ', ‖LogM ((((W2 A' B).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ
      (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat))‖ ≤ 8 * σ := by
    intro x Γ Γ'
    set W := (((W2 A' B).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x)) y μ (2 * h + 1) (offP h)
      (ordG h) x Γ Γ') : GLN) : Mat)
    have h1 : ‖W - 1‖ ≤ 7 * σ := hloop x Γ Γ'
    have h2 := norm_LogM_sub_le (W := W) (by linarith)
    have h3 : ‖LogM W‖ ≤ ‖W - 1‖ + 2 * ‖W - 1‖ ^ 2 := by
      have := norm_add_le (LogM W - (W - 1)) (W - 1)
      rw [sub_add_cancel] at this
      linarith
    have h4 : ‖W - 1‖ ^ 2 ≤ (7 * σ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith
  have hβ : ‖betaLog (ι := Pts h) (P := fun x => Ords (offP h x)) (W2 A' B) y μ (2 * h + 1) (offP h) (ordG h)‖ ≤
      8 * σ := by
    unfold betaLog
    refine (norm_sum_le _ _).trans ?_
    have hw := sum_wt_eq_one h
    calc ∑ x : Pts h, ‖∑ Γ, ∑ Γ', Average.wt (fun x : Pts h => Ords (offP h x)) (fun x : Pts h => Ords (offP h x))
            x • ((1 / Complex.I : ℂ) • LogM ((((W2 A' B).hol (lpath (ι := Pts h) (P := fun x => Ords (offP h x))
              y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat)))‖
        ≤ ∑ x : Pts h, ∑ Γ : Ords (offP h x), ∑ Γ' : Ords (offP h x),
            ‖Average.wt (fun x : Pts h => Ords (offP h x)) (fun x : Pts h => Ords (offP h x)) x‖ * (8 * σ) := by
          refine Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun Γ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun Γ' _ => ?_))
          rw [norm_smul, norm_smul, one_div, norm_inv, Complex.norm_I, _root_.inv_one, one_mul]
          exact mul_le_mul_of_nonneg_left (hlog x Γ Γ') (norm_nonneg _)
      _ = 8 * σ := by simp only [← Finset.sum_mul, hw, one_mul]
  -- the straight path
  have hseg : ‖(((W2 A' B).hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) : GLN) : Mat) - 1‖ ≤ 2 * σ := by
    refine (W2_hol_sub_one A' B _).trans ?_
    rw [length_segZ, Int.natAbs_natCast]
    have e : (((2 * h + 1 : ℕ) : ℕ) : ℝ) * s = σ := rfl
    rw [e]
    have := exp_small_bound hσ0 (by linarith)
    nlinarith
  -- the average
  have hE : ‖exp (Complex.I • betaLog (ι := Pts h) (P := fun x => Ords (offP h x)) (W2 A' B) y μ (2 * h + 1)
      (offP h) (ordG h)) - 1‖ ≤ 9 * σ := by
    set X := Complex.I • betaLog (ι := Pts h) (P := fun x => Ords (offP h x)) (W2 A' B) y μ (2 * h + 1)
      (offP h) (ordG h)
    have hX : ‖X‖ ≤ 8 * σ := by simp only [X, norm_smul, Complex.norm_I, one_mul]; exact hβ
    obtain ⟨h1, -⟩ := prod_exp_bound [X]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, List.sum_cons, List.sum_nil,
      add_zero] at h1
    have h2 := exp_small_bound (norm_nonneg X) (by linarith)
    have h3 : ‖exp X - 1‖ ≤ ‖exp X - 1 - X‖ + ‖X‖ := by
      have := norm_add_le (exp X - 1 - X) X; simpa using this
    have h4 : ‖X‖ ^ 2 ≤ (8 * σ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hX 2
    nlinarith
  have e : ((avgM (W2 A' B) y μ h : GLN) : Mat) - 1 =
      (exp (Complex.I • betaLog (ι := Pts h) (P := fun x => Ords (offP h x)) (W2 A' B) y μ (2 * h + 1) (offP h)
        (ordG h)) - 1) * (((W2 A' B).hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) : GLN) : Mat) +
      ((((W2 A' B).hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) : GLN) : Mat) - 1) := by
    simp only [avgM, avgLogU, Units.val_mul, expU_val]; noncomm_ring
  refine ⟨hloop, ?_⟩
  rw [e]
  have hsegn : ‖(((W2 A' B).hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) : GLN) : Mat)‖ ≤ 1 + 2 * σ := by
    have := norm_add_le ((((W2 A' B).hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) : GLN) : Mat) - 1) 1
    rw [sub_add_cancel] at this
    linarith [norm_one_mat_le (N := N)]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_mul_le _ _) le_rfl).trans ?_
  have := mul_le_mul hE hsegn (norm_nonneg _) (by positivity)
  nlinarith

/-- **The quotient**: `‖M(e^{iB}e^{iA'})(c)M(e^{iA'})(c)⁻¹ - id‖ ≤ 27σ`. -/
theorem quot_W2_lin (y : Site n) (μ : Fin 4) (A' B : Form1 N n)
    (hs : ((2 * h + 1 : ℕ) : ℝ) * (‖A'‖ + ‖B‖) ≤ 1 / 128) :
    ‖((avgM (W2 A' B) y μ h * (avgM (W2 A' 0) y μ h)⁻¹ : GLN) : Mat) - 1‖ ≤
      27 * (((2 * h + 1 : ℕ) : ℝ) * (‖A'‖ + ‖B‖)) := by
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  set σ := Lr * (‖A'‖ + ‖B‖)
  have hσ0 : 0 ≤ σ := by positivity
  have hσ' : Lr * (‖A'‖ + ‖(0 : Form1 N n)‖) ≤ σ := by
    rw [norm_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg B]) (by positivity)
  have h1 := (avgM_W2_lin y μ A' B hs).2
  have h2 := ((avgM_W2_lin y μ A' 0 (hσ'.trans hs)).2).trans (mul_le_mul_of_nonneg_left hσ' (by norm_num))
  have h3 := norm_inv_le_of_near_one (by linarith) h2
  set M := ((avgM (W2 A' B) y μ h : GLN) : Mat)
  set M' := ((avgM (W2 A' 0) y μ h : GLN) : Mat)
  have e : ((avgM (W2 A' B) y μ h * (avgM (W2 A' 0) y μ h)⁻¹ : GLN) : Mat) - 1 =
      ((M - 1) - (M' - 1)) * (((avgM (W2 A' 0) y μ h)⁻¹ : GLN) : Mat) := by
    rw [Units.val_mul, sub_sub_sub_cancel_right, sub_mul, ← Units.val_mul (avgM (W2 A' 0) y μ h), mul_inv_cancel,
      Units.val_one]
  rw [e]
  refine (norm_mul_le _ _).trans ?_
  have h4 : ‖(M - 1) - (M' - 1)‖ ≤ 24 * σ := by
    have := (norm_sub_le (M - 1) (M' - 1)).trans (add_le_add h1 h2); linarith
  have hinv : (1 - 12 * σ)⁻¹ ≤ 128 / 116 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  calc ‖(M - 1) - (M' - 1)‖ * ‖(((avgM (W2 A' 0) y μ h)⁻¹ : GLN) : Mat)‖ ≤ (24 * σ) * (128 / 116) :=
        mul_le_mul h4 (h3.trans hinv) (norm_nonneg _) (by positivity)
    _ ≤ 27 * σ := by nlinarith

/-! ### The values in `G` and in `𝔤` -/

variable {G : GaugeGroup N}

/-- `e^{iB}e^{iA'}` has values in `G` for `A'`, `B` with values in `𝔤`. -/
lemma W2_isG {A' B : Form1 N n} (hA' : ∀ ν z, A' ν z ∈ G.lie) (hB : ∀ ν z, B ν z ∈ G.lie) :
    IsGField G (W2 A' B) := fun ν z => by
  show expU (Complex.I • B ν z) * (expU (Complex.I • A' ν z) * 1) ∈ G.carrier
  rw [mul_one]
  exact G.carrier.mul_mem (exp_mem_of_lie G (hB ν z)) (exp_mem_of_lie G (hA' ν z))

/-- **`G(A', B) ∈ 𝔤`**: for `A'`, `B` with values in `𝔤`, `σ = L(‖A'‖ + ‖B‖) ≤ 1/128` and `27σ ≤ r`, where the
logarithm of an element of `G` within `r` of `id` lies in `i𝔤`. -/
theorem Gfun_mem_lie (hGc : IsClosed G.mats) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (y : Site n) (μ : Fin 4) {A' B : Form1 N n} (hA' : ∀ ν z, A' ν z ∈ G.lie) (hB : ∀ ν z, B ν z ∈ G.lie)
    (hs : ((2 * h + 1 : ℕ) : ℝ) * (‖A'‖ + ‖B‖) ≤ 1 / 128) (hr : 27 * (((2 * h + 1 : ℕ) : ℝ) * (‖A'‖ + ‖B‖)) ≤ r) :
    Gfun y μ h A' B ∈ G.lie := by
  set Lr : ℝ := ((2 * h + 1 : ℕ) : ℝ)
  have hσ0 : 0 ≤ Lr * (‖A'‖ + ‖B‖) := by positivity
  have hσ' : Lr * (‖A'‖ + ‖(0 : Form1 N n)‖) ≤ Lr * (‖A'‖ + ‖B‖) := by
    rw [norm_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg B]) (by positivity)
  have h0 : ∀ ν z, (0 : Form1 N n) ν z ∈ G.lie := fun _ _ => G.zero_mem_lie
  have hmem1 : avgM (W2 A' B) y μ h ∈ G.carrier :=
    avgM_mem_of_log_radius G hGc hLog (W2 A' B) (W2_isG hA' hB) y μ h fun x Γ Γ' =>
      ((avgM_W2_lin y μ A' B hs).1 x Γ Γ').trans (by linarith)
  have hmem0 : avgM (W2 A' 0) y μ h ∈ G.carrier :=
    avgM_mem_of_log_radius G hGc hLog (W2 A' 0) (W2_isG hA' h0) y μ h fun x Γ Γ' =>
      ((avgM_W2_lin y μ A' 0 (hσ'.trans hs)).1 x Γ Γ').trans (by linarith)
  have hq := quot_W2_lin y μ A' B hs
  have hmem : avgM (W2 A' B) y μ h * (avgM (W2 A' 0) y μ h)⁻¹ ∈ G.carrier :=
    G.carrier.mul_mem hmem1 (G.carrier.inv_mem hmem0)
  have hlie := hLog _ hmem (hq.trans hr)
  have e : W2 A' 0 = moveC (oneC (N := N)) A' := RelativeAverage.moveC_zero _
  rw [e] at hlie
  exact hlie

/-! ### A fixed point of a contraction in a closed set -/

/-- **The fixed point of a contraction of a ball which maps a closed set containing `0` into itself lies in the set**:
the iterates of `0` stay in the set and converge to the fixed point. -/
lemma fixed_mem_closed {Z : Type*} [NormedAddCommGroup Z] (Φ : Z → Z) {a : ℝ} (S : Set Z) (hS : IsClosed S)
    (h0 : (0 : Z) ∈ S) (hmap : ∀ z, ‖z‖ ≤ a → z ∈ S → ‖Φ z‖ ≤ a ∧ Φ z ∈ S)
    (hlip : ∀ z z', ‖z‖ ≤ a → ‖z'‖ ≤ a → ‖Φ z - Φ z'‖ ≤ 1 / 2 * ‖z - z'‖) (ha : 0 ≤ a) {w : Z} (hw : ‖w‖ ≤ a)
    (hfix : Φ w = w) : w ∈ S := by
  have hit : ∀ m : ℕ, ‖Φ^[m] 0‖ ≤ a ∧ Φ^[m] 0 ∈ S := by
    intro m
    induction m with
    | zero => exact ⟨by simpa using ha, h0⟩
    | succ m ih => rw [Function.iterate_succ_apply']; exact hmap _ ih.1 ih.2
  have hd : ∀ m : ℕ, ‖Φ^[m] 0 - w‖ ≤ (1 / 2) ^ m * ‖(0 : Z) - w‖ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      calc ‖Φ (Φ^[m] 0) - w‖ = ‖Φ (Φ^[m] 0) - Φ w‖ := by rw [hfix]
        _ ≤ 1 / 2 * ‖Φ^[m] 0 - w‖ := hlip _ _ (hit m).1 hw
        _ ≤ 1 / 2 * ((1 / 2) ^ m * ‖(0 : Z) - w‖) := by gcongr
        _ = (1 / 2) ^ (m + 1) * ‖(0 : Z) - w‖ := by ring
  have ht : Tendsto (fun m => Φ^[m] 0) atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun m => norm_nonneg _) hd ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const
      ‖(0 : Z) - w‖
  exact hS.mem_of_tendsto ht (Eventually.of_forall fun m => (hit m).2)

/-- `𝔤` as a real subspace of the matrices. -/
def lieSub (hG : G.LieInput) : Submodule ℝ Mat where
  carrier := G.lie
  add_mem' ha hb := hG.add_mem _ ha _ hb
  zero_mem' := G.zero_mem_lie
  smul_mem' c a ha := by rw [← Complex.coe_smul]; exact G.smul_mem_lie ha c

/-! ### (iv) in the setting of the lemma -/

section Lie

variable {rM : ℝ} {y : Site n} {μ : Fin 4} {V : Config N n} {u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A : Form1 N n} (H : BondHyp G h rM y μ V u A)

omit [NeZero n] in
lemma restrictC_mem_lie {X : Form1 N n} (hX : ∀ ν z, BondBc y h μ ν z → X ν z ∈ G.lie) :
    ∀ ν z, restrictC y h μ X ν z ∈ G.lie := by
  intro ν z
  unfold restrictC
  split_ifs with hb
  · exact hX ν z hb
  · exact G.zero_mem_lie

include H

lemma Tmap_mem_lie {B : Form1 N n} (hB : ∀ ν z, B ν z ∈ G.lie) : ∀ ν z, Tmap y μ h u B ν z ∈ G.lie := by
  intro ν z
  rw [Tmap_apply]
  unfold restrictC
  split_ifs with hb
  · exact GaugeGroup.Ad_mem_lie (H.u_G z hb.1) (hB ν z)
  · exact G.zero_mem_lie

/-- **`F(V; B) ∈ 𝔤`** for `A` and `B` with values in `𝔤` and `‖B‖_c < r₀`, with `r_M ≤ r_G/(16L)`. -/
theorem unitLog_mem_lie (hGc : IsClosed G.mats) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) (hA : ∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie)
    {B : Form1 N n} (hB : ∀ ν z, B ν z ∈ G.lie) (hBs : normC y h μ B < r0 h rM) :
    unitLog V B y μ h ∈ G.lie := by
  rw [unitLog_eq_T H]
  have hLpos := Lr_pos h
  have hA0 : ‖restrictC y h μ A‖ < r0 h rM := norm_A0_lt H hrM
  have hT : ‖Tmap y μ h u B‖ < r0 h rM := by rw [norm_Tmap H]; exact hBs
  have hLr : ((2 * h + 1 : ℕ) : ℝ) * r0 h rM ≤ 1 / 256 := Lr_mul_r0 h rM
  have hr0 : r0 h rM ≤ rM / 4 := min_le_right _ _
  have h1 : ((2 * h + 1 : ℕ) : ℝ) * r0 h rM ≤ r / 64 := by
    have hL' : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := hLpos
    have : r0 h rM ≤ r / (64 * ((2 * h + 1 : ℕ) : ℝ)) := by
      calc r0 h rM ≤ rM / 4 := hr0
        _ ≤ r / (16 * ((2 * h + 1 : ℕ) : ℝ)) / 4 := by linarith [hrMG]
        _ = r / (64 * ((2 * h + 1 : ℕ) : ℝ)) := by field_simp; ring
    calc ((2 * h + 1 : ℕ) : ℝ) * r0 h rM ≤ ((2 * h + 1 : ℕ) : ℝ) * (r / (64 * ((2 * h + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left this hL'.le
      _ = r / 64 := by field_simp
  have h2 : ((2 * h + 1 : ℕ) : ℝ) * (‖restrictC y h μ A‖ + ‖Tmap y μ h u B‖) ≤
      2 * (((2 * h + 1 : ℕ) : ℝ) * r0 h rM) := by
    have hL' : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) := hLpos
    nlinarith
  have hr0p := r0_pos (h := h) hrM
  have hLr0 : 0 ≤ ((2 * h + 1 : ℕ) : ℝ) * r0 h rM := by positivity
  refine Gfun_mem_lie hGc hLog y μ (restrictC_mem_lie hA) (Tmap_mem_lie H hB) ?_ ?_
  · linarith
  · linarith

/-- `L(Q̃B)(c) ∈ 𝔤` for `B` with values in `𝔤`. -/
theorem LQt_mem_lie (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) (hA : ∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie)
    {B : Form1 N n} (hB : ∀ ν z, B ν z ∈ G.lie) :
    ((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h B ∈ G.lie := by
  rw [← ContinuousLinearMap.smul_apply, LQt_eq H]
  refine QLie.fderiv_mem_real (fun B' => unitLog V B' y μ h) (GaugeGroup.isClosed_lie hGc) G.zero_mem_lie
    (fun a ha b hb => by simpa [sub_eq_add_neg] using hG.add_mem _ ha _ (G.neg_mem_lie hb))
    (fun r a ha => G.smul_mem_lie ha r) B ?_
  have hr0 := r0_pos (h := h) hrM
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ‖(t : ℂ)‖ * normC y h μ B < r0 h rM := by
    have hT : Tendsto (fun t : ℝ => ‖(t : ℂ)‖ * normC y h μ B) (𝓝 0) (𝓝 (‖((0 : ℝ) : ℂ)‖ * normC y h μ B)) :=
      ((continuous_norm.comp Complex.continuous_ofReal).mul continuous_const).tendsto 0
    rw [Complex.ofReal_zero, norm_zero, zero_mul] at hT
    exact hT (Iio_mem_nhds hr0)
  filter_upwards [hev] with t ht
  refine unitLog_mem_lie H hGc hLog hrM hrMG hA (fun ν z => ?_) ?_
  · rw [Pi.smul_apply, Pi.smul_apply]; exact G.smul_mem_lie (hB ν z) t
  · rw [normC_smul]; exact ht

omit H in
lemma deltaB_mem_lie {Z : Mat} (hZ : Z ∈ G.lie) : ∀ ν z, deltaB (bZero y μ h) Z ν z ∈ G.lie := by
  intro ν z
  simp only [deltaB, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply]
  by_cases hν : ν = (bZero y μ h).1
  · rw [hν, Pi.single_eq_same]
    by_cases hz : z = (bZero y μ h).2
    · rw [hz, Pi.single_eq_same]; exact hZ
    · rw [Pi.single_eq_of_ne hz]; exact G.zero_mem_lie
  · rw [Pi.single_eq_of_ne hν]; exact G.zero_mem_lie

/-- **`q_c` maps `𝔤` to itself.** -/
theorem qc_mem_lie (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) (hA : ∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie)
    {Z : Mat} (hZ : Z ∈ G.lie) : qc V y μ h Z ∈ G.lie := by
  have h1 := LQt_mem_lie H hG hGc hLog hrM hrMG hA (B := deltaB (bZero y μ h) Z)
    (deltaB_mem_lie (y := y) (μ := μ) (h := h) hZ)
  have hL : ((2 * h + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : qc V y μ h Z = ((((2 * h + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
      (((2 * h + 1 : ℕ) : ℂ) • Qt V y μ h (deltaB (bZero y μ h) Z)) := by
    rw [qc, ContinuousLinearMap.comp_apply, smul_smul]
    push_cast at hL ⊢
    rw [inv_mul_cancel₀ hL, one_smul]
  rw [e]
  exact G.smul_mem_lie h1 _

/-- **`C̃(B)(c) ∈ 𝔤`** for `B` with values in `𝔤` and `‖B‖_c < r₀`. -/
theorem Ct_mem_lie (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) (hA : ∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie)
    {B : Form1 N n} (hB : ∀ ν z, B ν z ∈ G.lie) (hBs : normC y h μ B < r0 h rM) :
    Ct V B y μ h ∈ G.lie := by
  rw [Ct, sub_eq_add_neg]
  exact hG.add_mem _ (unitLog_mem_lie H hGc hLog hrM hrMG hA hB hBs) _
    (G.neg_mem_lie (LQt_mem_lie H hG hGc hLog hrM hrMG hA hB))

/-- **`(Lq_c)⁻¹` maps `𝔤` to itself**: `Lq_c` maps the finite-dimensional real space `𝔤` injectively into itself. -/
theorem inv_mem_lie [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) (hA : ∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie)
    {Z : Mat} (hZ : Z ∈ G.lie) : Ring.inverse (((2 * h + 1 : ℕ) : ℂ) • qc V y μ h) Z ∈ G.lie := by
  set Q := ((2 * h + 1 : ℕ) : ℂ) • qc V y μ h
  have hQmem : ∀ W ∈ G.lie, Q W ∈ G.lie := fun W hW => by
    show ((2 * h + 1 : ℕ) : ℂ) • qc V y μ h W ∈ G.lie
    have e : ((2 * h + 1 : ℕ) : ℂ) = (((2 * h + 1 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [e]
    exact G.smul_mem_lie (qc_mem_lie H hG hGc hLog hrM hrMG hA hW) _
  have hU := (q_unit H hrM).1
  have hinj : Function.Injective Q := by
    intro W W' hWW
    have := congrArg (fun X => (Ring.inverse Q : Mat →L[ℂ] Mat) X) hWW
    rwa [← ContinuousLinearMap.mul_apply, ← ContinuousLinearMap.mul_apply, Ring.inverse_mul_cancel Q hU,
      ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply] at this
  let T : lieSub hG →ₗ[ℝ] lieSub hG :=
    { toFun := fun w => ⟨Q w, hQmem w w.2⟩
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by
        ext
        simp only [SetLike.val_smul, RingHom.id_apply]
        rw [← Complex.coe_smul, map_smul, Complex.coe_smul] }
  have hTinj : Function.Injective T := fun a b hab => Subtype.ext (hinj (congrArg Subtype.val hab))
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 hTinj) ⟨Z, hZ⟩
  have hw' : Q w = Z := congrArg Subtype.val hw
  rw [← hw', ← ContinuousLinearMap.mul_apply, Ring.inverse_mul_cancel Q hU, ContinuousLinearMap.one_apply]
  exact w.2

/-- The map `Φ_c(z) = C̃(B - δ_c(Lq_c)⁻¹z)(c)` maps the ball of radius `a₇` into itself. -/
theorem Phi_maps [NeZero N] (hrM : 0 < rM) {B : Form1 N n} (hB : normC y h μ B ≤ a7 h rM) {z : Mat}
    (hz : ‖z‖ ≤ a7 h rM) : ‖Ct V (B - iotaC V y μ h z) y μ h‖ ≤ a7 h rM := by
  have hr := r0_pos (h := h) hrM
  have ha := a7_pos (h := h) hrM
  have hL := Lr_ge_one h
  have hL3 : 1 ≤ Lr h ^ 3 := one_le_pow₀ hL
  obtain ⟨h1, h2, h3⟩ := arg_small H hrM hB hz
  have hs : normC y h μ (B - iotaC V y μ h z) ≤ 3 * Lr h ^ 3 * a7 h rM := by linarith
  have hs0 : 0 ≤ normC y h μ (B - iotaC V y μ h z) := norm_nonneg _
  refine (Ct_bound H hrM _ (by linarith)).trans ?_
  have e : 4 * (3 * Lr h ^ 3 * a7 h rM) ^ 2 / r0 h rM ^ 2 = 3 / 16 * a7 h rM := by
    unfold a7; field_simp; ring
  calc 4 * normC y h μ (B - iotaC V y μ h z) ^ 2 / r0 h rM ^ 2 ≤ 4 * (3 * Lr h ^ 3 * a7 h rM) ^ 2 / r0 h rM ^ 2 := by
        gcongr
    _ ≤ a7 h rM := by rw [e]; linarith

/-- `Φ_c` is Lipschitz with the constant `1/2` on the ball of radius `a₇`. -/
theorem Phi_lipschitz [NeZero N] (hrM : 0 < rM) {B : Form1 N n} (hB : normC y h μ B ≤ a7 h rM) {z z' : Mat}
    (hz : ‖z‖ ≤ a7 h rM) (hz' : ‖z'‖ ≤ a7 h rM) :
    ‖Ct V (B - iotaC V y μ h z) y μ h - Ct V (B - iotaC V y μ h z') y μ h‖ ≤ 1 / 2 * ‖z - z'‖ := by
  have hr := r0_pos (h := h) hrM
  have ha := a7_pos (h := h) hrM
  have hL := Lr_ge_one h
  have hL3 : 1 ≤ Lr h ^ 3 := one_le_pow₀ hL
  obtain ⟨h1, h2, h3⟩ := arg_small H hrM hB hz
  obtain ⟨h1', h2', h3'⟩ := arg_small H hrM hB hz'
  have hlip := Ct_lipschitz H hrM (B - iotaC V y μ h z) (B - iotaC V y μ h z') (by linarith) (by linarith)
  have ediff : (B - iotaC V y μ h z) - (B - iotaC V y μ h z') = iotaC V y μ h (z' - z) := by
    rw [map_sub]; abel
  rw [ediff] at hlip
  have hι := normC_iotaC H hrM (z' - z)
  rw [norm_sub_rev] at hι
  have hmax : max (normC y h μ (B - iotaC V y μ h z)) (normC y h μ (B - iotaC V y μ h z')) ≤ 3 * Lr h ^ 3 * a7 h rM :=
    max_le (by linarith) (by linarith)
  have hm0 : 0 ≤ max (normC y h μ (B - iotaC V y μ h z)) (normC y h μ (B - iotaC V y μ h z')) :=
    le_max_of_le_left (norm_nonneg _)
  have hn0 : 0 ≤ normC y h μ (iotaC V y μ h (z' - z)) := norm_nonneg _
  have e : 16 / r0 h rM ^ 2 * (3 * Lr h ^ 3 * a7 h rM) * (2 * Lr h ^ 3 * ‖z - z'‖) = 1 / 2 * ‖z - z'‖ := by
    unfold a7; field_simp; ring
  calc _ ≤ 16 / r0 h rM ^ 2 * max (normC y h μ (B - iotaC V y μ h z)) (normC y h μ (B - iotaC V y μ h z')) *
          normC y h μ (iotaC V y μ h (z' - z)) := hlip
    _ ≤ 16 / r0 h rM ^ 2 * (3 * Lr h ^ 3 * a7 h rM) * (2 * Lr h ^ 3 * ‖z - z'‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hmax (div_nonneg (by norm_num) (sq_nonneg _))) hι hn0
          (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (by positivity) ha.le))
    _ = 1 / 2 * ‖z - z'‖ := e

/-- **`D̃(B)(c) ∈ 𝔤`** for `B` with values in `𝔤` and `‖B‖_c ≤ a₇`. -/
theorem Dt_mem_lie [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr h)) (hA : ∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie)
    {B : Form1 N n} (hB : ∀ ν z, B ν z ∈ G.lie) (hBs : normC y h μ B ≤ a7 h rM) :
    Dt V y μ h (a7 h rM) B ∈ G.lie := by
  have ha := a7_pos (h := h) hrM
  obtain ⟨hD1, hD2⟩ := Dt_spec H hrM B hBs
  refine fixed_mem_closed (fun z => Ct V (B - iotaC V y μ h z) y μ h) G.lie (GaugeGroup.isClosed_lie hGc)
    G.zero_mem_lie (fun z hz hzl => ⟨Phi_maps H hrM hBs hz, ?_⟩) (fun z z' hz hz' => Phi_lipschitz H hrM hBs hz hz')
    ha.le hD1 hD2
  have hι : ∀ ν x, iotaC V y μ h z ν x ∈ G.lie := by
    simp only [iotaC, ContinuousLinearMap.comp_apply]
    exact deltaB_mem_lie (inv_mem_lie H hG hGc hLog hrM hrMG hA hzl)
  obtain ⟨h1, h2, h3⟩ := arg_small H hrM hBs hz
  have hr := r0_pos (h := h) hrM
  refine Ct_mem_lie H hG hGc hLog hrM hrMG hA (fun ν x => ?_) (by linarith)
  rw [Pi.sub_apply, Pi.sub_apply, sub_eq_add_neg]
  exact hG.add_mem _ (hB ν x) _ (G.neg_mem_lie (hι ν x))

end Lie

end RetainedUnit
end CoreLean

end
