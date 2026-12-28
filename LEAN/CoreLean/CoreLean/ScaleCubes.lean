module

public import CoreLean.TW12
public import CoreLean.CubeGaugeDef
public import CoreLean.P3B8
public import CoreLean.RetainedNearAnalytic
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # `def:scale-cubes` and `lem:scale-partition`(i)–(iii)

BALABAN_CORE.tex (`959793639893`), `def:scale-cubes` and `lem:scale-partition`(i)–(iii) with their proofs.

The cubes at scale `m ∈ [n]₀` are the cubes of the side `2Ma_m` with the corner indices `k : Fin 4 → Fin q_m`
(`stepCube S m k`, the cubes of the step for `m = n`), with the functions `ζ^{(m)}_□ = cubeZeta` of the side
`Ma_m = stepSide S m` (`scaleZeta`). A cube at scale `m` is good if `□^{∼8} ⊂ Ω_{m+1}` (`IsGood`, the core's `𝒢_l`
with `l = m + 1`), `b_{m+1} = 1 − Σ_{good}ζ^{(m)}_□` (`badFn S m`), and the partition of the sequence is indexed by
`Option (Σ m ≤ n, good cubes at scale m)` (`GIdx`, `none` the symbol `∅`): `ζ_□ = ζ^{(m)}_□Π_{m < m' ⩽ n}b_{m'+1}` and
`ζ_∅ = Π_{m' ⩽ n}b_{m'+1}` (`seqZeta`), with `s_□ = Ma_m`, `s_∅ = Ma₀` (`seqSide`). The `ℓ^∞`-distance of a point
from `Ω^c` is expressed by the norms `‖y − w‖` of the torus, `w ∉ Ω`.

* `norm_eq_abs_rep`, `scaleZeta_near`: `ζ^{(m)}_□(y) ≠ 0` gives `|y − y_□|_∞ < ⅔Ma_m`;
* `scale_partition_i`, `scale_partition_ii_one`, `scale_partition_ii_zero`, `scale_partition_iii`,
  `scale_partition_iii_empty`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet RetainedNear

variable (S : SeqDom)

/-- **`ζ^{(m)}_□`** of the cube at scale `m` with the corner index `k`, at a point of the torus. -/
def scaleZeta (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) (y : Tor (ellT S.L S.mT)) : ℝ :=
  cubeZeta (ellT S.L S.mT) (stepSide S m) k y

/-- `□^{∼8}` of a cube at scale `m` (the operation `∼` of `π_m`). -/
def cube8 (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) : Set (Tor (ellT S.L S.mT)) :=
  tildeIter S (gridSide S (S.L ^ S.mM) m) 8 (stepCube S m k)

/-- **A good cube at scale `m`**: `□^{∼8} ⊂ Ω_{m+1}` (`𝒢_{m+1}`). -/
def IsGood (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) : Prop := cube8 S m k ⊆ S.Ω (m + 1)

open Classical in
/-- **`b_{m+1} = 1 − Σ_{□ ∈ 𝒢_{m+1}}ζ^{(m)}_□`** (`eq:bad-function`). -/
def badFn (m : ℕ) (y : Tor (ellT S.L S.mT)) : ℝ :=
  1 - ∑ k : Fin 4 → Fin (stepQ S m), if IsGood S m k then scaleZeta S m k y else 0

/-- **The index set `𝒢`** of the partition of the sequence: `none` is the symbol `∅`, `some ⟨m, k⟩` the good cube `k`
at scale `m` (the core's `□ ∈ 𝒢_{m+1}`). -/
abbrev GIdx (n : ℕ) : Type := Option (Σ m : Fin (n + 1), {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})

open Classical in
noncomputable instance (n : ℕ) : Fintype (GIdx S n) := inferInstance

/-- **The partition of the sequence** (`eq:sequence-partition`). -/
def seqZeta (n : ℕ) : GIdx S n → Tor (ellT S.L S.mT) → ℝ
  | none => fun y => ∏ m ∈ Finset.range (n + 1), badFn S m y
  | some ⟨m, k⟩ => fun y => scaleZeta S m k.1 y * ∏ m' ∈ Finset.Ioc (m : ℕ) n, badFn S m' y

/-- **`s_□`**: `Ma_m` for a cube at scale `m`, `Ma₀` for `∅`. -/
def seqSide (n : ℕ) : GIdx S n → ℝ
  | none => stepSide S 0
  | some ⟨m, _⟩ => stepSide S m

variable {S}

/-- The norm of a point of the circle is the modulus of its representative in `[−p/2, p/2)`. -/
lemma norm_eq_abs_rep {p : ℝ} [Fact (0 < p)] (z : AddCircle p) : ‖z‖ = |rep p z| := by
  have hp : 0 < p := Fact.out
  have h := rep_mem p z
  conv_lhs => rw [← coe_rep p z]
  refine (AddCircle.norm_coe_eq_abs_iff (p := p) (x := rep p z) hp.ne').2 ?_
  rw [abs_of_pos hp, abs_le]
  constructor <;> linarith [h.1, h.2]

/-- **`ζ^{(m)}_□(y) ≠ 0` gives `|y − y_□|_∞ < ⅔Ma_m`.** -/
lemma scaleZeta_near (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) {y : Tor (ellT S.L S.mT)} (h : scaleZeta S m k y ≠ 0) :
    ‖y - cornerPt S m k‖ < 2 / 3 * stepSide S m := by
  have hs := stepSide_pos S m
  refine (pi_norm_lt_iff (by positivity)).2 fun ν => ?_
  have h1 := cubeZeta_support (ellT S.L S.mT) (stepSide S m) hs k y h ν
  rw [Pi.sub_apply, norm_eq_abs_rep]
  exact h1

lemma mem_cube8 {m : ℕ} (hm : m ≤ S.k) (k : Fin 4 → Fin (stepQ S m)) {w : Tor (ellT S.L S.mT)} :
    w ∈ cube8 S m k ↔ ‖w - cornerPt S m k‖ ≤ 9 * stepSide S m := by
  unfold cube8
  rw [tildeIter_stepCube S hm k 8, mem_cell]
  push_cast
  constructor <;> intro h <;> linarith

open Classical in
lemma badFn_eq (m : ℕ) (y : Tor (ellT S.L S.mT)) :
    badFn S m y = 1 - ∑ k ∈ Finset.univ.filter (IsGood S m), scaleZeta S m k y := by
  unfold badFn; rw [Finset.sum_filter]

lemma scaleZeta_sum {m : ℕ} (hm : m ≤ S.k) (y : Tor (ellT S.L S.mT)) :
    ∑ k : Fin 4 → Fin (stepQ S m), scaleZeta S m k y = 1 :=
  cubeZeta_sum' (two_le_stepQ S m) (stepSide_pos S m) (ellT_eq_stepQ S hm) y

open Classical in
/-- `b_{m+1} ∈ [0, 1]`. -/
lemma badFn_mem {m : ℕ} (hm : m ≤ S.k) (y : Tor (ellT S.L S.mT)) : 0 ≤ badFn S m y ∧ badFn S m y ≤ 1 := by
  have h0 : ∀ k, 0 ≤ (if IsGood S m k then scaleZeta S m k y else 0) := fun k => by
    split_ifs
    · exact cubeZeta_nonneg _ _ k y
    · exact le_rfl
  have h1 : ∑ k : Fin 4 → Fin (stepQ S m), (if IsGood S m k then scaleZeta S m k y else 0) ≤ 1 := by
    rw [← scaleZeta_sum hm y]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs
    · exact le_rfl
    · exact cubeZeta_nonneg _ _ k y
  unfold badFn
  exact ⟨by linarith, by linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => h0 k]⟩

/-- **`lem:scale-partition`(i)**: the functions `b` and `ζ_□` have values in `[0, 1]`, and `Σ_{□ ∈ 𝒢}ζ_□ = 1`. -/
theorem scale_partition_i {n : ℕ} (hn : n ≤ S.k) (y : Tor (ellT S.L S.mT)) :
    (∀ m, m ≤ n → 0 ≤ badFn S m y ∧ badFn S m y ≤ 1) ∧
    (∀ i : GIdx S n, 0 ≤ seqZeta S n i y ∧ seqZeta S n i y ≤ 1) ∧ ∑ i : GIdx S n, seqZeta S n i y = 1 := by
  classical
  have hb : ∀ m, m ≤ n → 0 ≤ badFn S m y ∧ badFn S m y ≤ 1 := fun m hm => badFn_mem (hm.trans hn) y
  have hprod : ∀ s : Finset ℕ, (∀ m ∈ s, m ≤ n) →
      0 ≤ ∏ m ∈ s, badFn S m y ∧ ∏ m ∈ s, badFn S m y ≤ 1 := fun s hs =>
    ⟨Finset.prod_nonneg fun m hm => (hb m (hs m hm)).1,
      Finset.prod_le_one₀ (fun m hm => (hb m (hs m hm)).1) fun m hm => (hb m (hs m hm)).2⟩
  refine ⟨hb, fun i => ?_, ?_⟩
  · rcases i with _ | ⟨m, k⟩
    · exact hprod _ fun m hm => by rw [Finset.mem_range] at hm; omega
    · obtain ⟨p0, p1⟩ := hprod (Finset.Ioc (m : ℕ) n) fun m' hm' => (Finset.mem_Ioc.1 hm').2
      refine ⟨mul_nonneg (cubeZeta_nonneg _ _ _ _) p0, ?_⟩
      calc scaleZeta S m k.1 y * ∏ m' ∈ Finset.Ioc (m : ℕ) n, badFn S m' y ≤ 1 * 1 :=
            mul_le_mul (cubeZeta_le_one _ _ _ _) p1 p0 zero_le_one
        _ = 1 := one_mul 1
  · -- the telescoping sum with `Q_m = Π_{m ⩽ m' ⩽ n}b_{m'+1}`
    set Q : ℕ → ℝ := fun m => ∏ m' ∈ Finset.Ico m (n + 1), badFn S m' y with hQ
    have hgood : ∀ m : Fin (n + 1), ∑ k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k},
        seqZeta S n (some ⟨m, k⟩) y = Q ((m : ℕ) + 1) - Q m := fun m => by
      have e1 : ∑ k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}, seqZeta S n (some ⟨m, k⟩) y =
          (∑ k ∈ Finset.univ.filter (IsGood S m), scaleZeta S m k y) *
            ∏ m' ∈ Finset.Ioc (m : ℕ) n, badFn S m' y := by
        rw [Finset.sum_mul, Finset.sum_subtype (p := IsGood S m) (Finset.univ.filter (IsGood S m)) (fun x => by simp)
          (fun k => scaleZeta S m k y * ∏ m' ∈ Finset.Ioc (m : ℕ) n, badFn S m' y)]
        rfl
      have e2 : Finset.Ioc (m : ℕ) n = Finset.Ico ((m : ℕ) + 1) (n + 1) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
      have e3 : Q m = badFn S m y * Q ((m : ℕ) + 1) := by
        simp only [hQ]
        rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : (m : ℕ) < n + 1)]
      rw [e1, e2, e3, badFn_eq]
      show (∑ k ∈ Finset.univ.filter (IsGood S m), scaleZeta S m k y) * Q ((m : ℕ) + 1) = _
      ring
    rw [Fintype.sum_option, Fintype.sum_sigma]
    simp only [hgood]
    rw [Fin.sum_univ_eq_sum_range (fun m => Q (m + 1) - Q m) (n + 1), Finset.sum_range_sub]
    have hQn : Q (n + 1) = 1 := by simp [hQ]
    have hQ0 : seqZeta S n none y = Q 0 := by
      show ∏ m ∈ Finset.range (n + 1), badFn S m y = _
      simp only [hQ, Finset.range_eq_Ico]
    rw [hQ0, hQn]; ring

/-- **`lem:scale-partition`(ii), first part**: `b_{m+1}(y) = 1` unless `dist_∞(y, Ω_{m+1}^c) > 8Ma_m`. -/
theorem scale_partition_ii_one {m : ℕ} (hm : m ≤ S.k) {y : Tor (ellT S.L S.mT)} (hb : badFn S m y ≠ 1) :
    ∀ w ∉ S.Ω (m + 1), 8 * stepSide S m < ‖y - w‖ := by
  classical
  intro w hw
  have hs := stepSide_pos S m
  obtain ⟨k, hk⟩ : ∃ k, IsGood S m k ∧ scaleZeta S m k y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hb
    unfold badFn
    rw [Finset.sum_eq_zero fun k _ => ?_, sub_zero]
    split_ifs with hg
    · exact hcon k hg
    · rfl
  have h1 := scaleZeta_near m k hk.2
  have h2 : 9 * stepSide S m < ‖w - cornerPt S m k‖ := by
    by_contra hle; push Not at hle
    exact hw (hk.1 ((mem_cube8 hm k).2 hle))
  have htri : ‖w - cornerPt S m k‖ ≤ ‖y - w‖ + ‖y - cornerPt S m k‖ := by
    have e : w - cornerPt S m k = -(y - w) + (y - cornerPt S m k) := by abel
    rw [e]; exact (norm_add_le _ _).trans (by rw [norm_neg])
  linarith

/-- **`lem:scale-partition`(ii), second part**: `b_{m+1}(y) = 0` if `dist_∞(y, Ω_{m+1}^c) ⩾ 10Ma_m`. -/
theorem scale_partition_ii_zero {m : ℕ} (hm : m ≤ S.k) {y : Tor (ellT S.L S.mT)}
    (hfar : ∀ w ∉ S.Ω (m + 1), 10 * stepSide S m ≤ ‖y - w‖) : badFn S m y = 0 := by
  classical
  have hs := stepSide_pos S m
  have hgood : ∀ k, scaleZeta S m k y ≠ 0 → IsGood S m k := fun k hk z hz => by
    by_contra hzΩ
    have h1 := scaleZeta_near m k hk
    have h2 := (mem_cube8 hm k).1 hz
    have h3 := hfar z hzΩ
    have htri : ‖y - z‖ ≤ ‖y - cornerPt S m k‖ + ‖z - cornerPt S m k‖ := by
      have e : y - z = (y - cornerPt S m k) - (z - cornerPt S m k) := by abel
      rw [e]; exact norm_sub_le _ _
    linarith
  unfold badFn
  rw [← scaleZeta_sum hm y]
  have e : ∀ k, (if IsGood S m k then scaleZeta S m k y else 0) = scaleZeta S m k y := fun k => by
    split_ifs with hg
    · rfl
    · by_contra hne; exact hg (hgood k (Ne.symm hne))
  simp only [e, sub_self]

/-- The separation `eq:separation` at a point of `Ω_{j+1}`: every point outside `Ω_j` is farther than `RMa_j`. -/
lemma sep_point {j : ℕ} (hj1 : 1 ≤ j) (hjk : j < S.k) {x w : Tor (ellT S.L S.mT)} (hx : x ∈ S.Ω (j + 1))
    (hw : w ∉ S.Ω j) : ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < ‖x - w‖ := by
  have h := S.sep j hj1 hjk ⟨w, hw⟩ ⟨x, hx⟩
  refine h.trans_le ?_
  rw [← dist_eq_norm, dist_comm]
  exact setDist_le hw hx

/-- **`lem:scale-partition`(iii)** for a good cube. -/
theorem scale_partition_iii {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) {y : Tor (ellT S.L S.mT)}
    (h : seqZeta S n (some ⟨m, k⟩) y ≠ 0) :
    ‖y - cornerPt S m k.1‖ < 2 / 3 * stepSide S m ∧ (∀ w ∉ S.Ω ((m : ℕ) + 1), 8 * stepSide S m < ‖y - w‖) ∧
      (∀ m' : ℕ, (m : ℕ) < m' → m' ≤ n → ∃ w ∉ S.Ω (m' + 1), ‖y - w‖ < 10 * stepSide S m') ∧
      y ∉ S.Ω ((m : ℕ) + 3) := by
  classical
  have hm : (m : ℕ) ≤ S.k := by omega
  have hz : scaleZeta S m k.1 y ≠ 0 := fun h0 => h (by show scaleZeta S m k.1 y * _ = 0; rw [h0, zero_mul])
  have hbad : ∀ m' ∈ Finset.Ioc (m : ℕ) n, badFn S m' y ≠ 0 := fun m' hm' h0 =>
    h (by show scaleZeta S m k.1 y * _ = 0; rw [Finset.prod_eq_zero hm' h0, mul_zero])
  have hs := stepSide_pos S m
  have hnear := scaleZeta_near m k.1 hz
  -- the distance from `Ω_{m+1}^c`
  have hfar : ∀ w ∉ S.Ω ((m : ℕ) + 1), 8 * stepSide S m < ‖y - w‖ := by
    intro w hw
    have h2 : 9 * stepSide S m < ‖w - cornerPt S m k.1‖ := by
      by_contra hle; push Not at hle
      exact hw (k.2 ((mem_cube8 hm k.1).2 hle))
    have htri : ‖w - cornerPt S m k.1‖ ≤ ‖y - w‖ + ‖y - cornerPt S m k.1‖ := by
      have e : w - cornerPt S m k.1 = -(y - w) + (y - cornerPt S m k.1) := by abel
      rw [e]; exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith
  -- the distances from `Ω_{m'+1}^c`, `m < m' ⩽ n`
  have hnear' : ∀ m' : ℕ, (m : ℕ) < m' → m' ≤ n → ∃ w ∉ S.Ω (m' + 1), ‖y - w‖ < 10 * stepSide S m' := by
    intro m' h1 h2
    by_contra hcon
    push Not at hcon
    exact hbad m' (Finset.mem_Ioc.2 ⟨h1, h2⟩) (scale_partition_ii_zero (by omega) hcon)
  refine ⟨hnear, hfar, hnear', fun hy => ?_⟩
  -- `y ∈ Ω_{m+3}` would contradict the bound at `m' = m + 1` by the separation
  have hm3 : (m : ℕ) + 3 ≤ n + 1 := by
    by_contra hlt; push Not at hlt
    have hsub : S.Ω ((m : ℕ) + 3) ⊆ S.Ω (n + 2) := by
      have : ∀ a b : ℕ, a ≤ b → S.Ω b ⊆ S.Ω a := fun a b hab => by
        induction b, hab using Nat.le_induction with
        | base => exact subset_rfl
        | succ b _ ih => exact (S.Ω_succ b).trans ih
      exact this _ _ (by omega)
    rw [hΩ] at hsub; exact hsub hy
  obtain ⟨w, hw, hwd⟩ := hnear' ((m : ℕ) + 1) (by omega) (by omega)
  have hsep := sep_point (S := S) (j := (m : ℕ) + 2) (by omega) (by omega) hy hw
  have hR' : (10 : ℝ) * stepSide S ((m : ℕ) + 1) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k ((m : ℕ) + 2) := by
    unfold stepSide
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have hR27 : (27 : ℝ) ≤ S.R := by exact_mod_cast hR
    have hsp : sp S.L S.k ((m : ℕ) + 2) = S.L * sp S.L S.k ((m : ℕ) + 1) := by
      rw [WalkFamilies.sp_eq_a0, WalkFamilies.sp_eq_a0, pow_succ]; ring
    rw [hsp]; push_cast
    have hp : 0 ≤ (S.L : ℝ) ^ S.mM * sp S.L S.k ((m : ℕ) + 1) :=
      mul_nonneg (by positivity) (Lattices.sp_pos (k := S.k) S.Lpos _).le
    nlinarith [mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ S.R * S.L by nlinarith) hp]
  linarith

/-- **`lem:scale-partition`(iii)** for `∅`. -/
theorem scale_partition_iii_empty {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    {y : Tor (ellT S.L S.mT)} (h : seqZeta S n none y ≠ 0) :
    (∀ m' : ℕ, m' ≤ n → ∃ w ∉ S.Ω (m' + 1), ‖y - w‖ < 10 * stepSide S m') ∧ y ∉ S.Ω 2 := by
  classical
  have hbad : ∀ m' ∈ Finset.range (n + 1), badFn S m' y ≠ 0 := fun m' hm' h0 =>
    h (by show ∏ m ∈ Finset.range (n + 1), badFn S m y = 0; exact Finset.prod_eq_zero hm' h0)
  have hnear' : ∀ m' : ℕ, m' ≤ n → ∃ w ∉ S.Ω (m' + 1), ‖y - w‖ < 10 * stepSide S m' := by
    intro m' h2
    by_contra hcon
    push Not at hcon
    exact hbad m' (Finset.mem_range.2 (by omega)) (scale_partition_ii_zero (by omega) hcon)
  refine ⟨hnear', fun hy => ?_⟩
  have hn1 : 1 ≤ n := by
    by_contra h0; push Not at h0
    have : n = 0 := by omega
    subst this
    rw [hΩ] at hy; exact hy
  obtain ⟨w, hw, hwd⟩ := hnear' 0 (by omega)
  have hsep := sep_point (S := S) (j := 1) le_rfl (by omega) hy hw
  have hR' : (10 : ℝ) * stepSide S 0 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k 1 := by
    unfold stepSide
    have hL : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    have hR27 : (27 : ℝ) ≤ S.R := by exact_mod_cast hR
    have hsp : sp S.L S.k 1 = S.L * sp S.L S.k 0 := by
      rw [WalkFamilies.sp_eq_a0, WalkFamilies.sp_eq_a0]; ring
    rw [hsp]; push_cast
    have hp : 0 ≤ (S.L : ℝ) ^ S.mM * sp S.L S.k 0 :=
      mul_nonneg (by positivity) (Lattices.sp_pos (k := S.k) S.Lpos _).le
    nlinarith [mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ S.R * S.L by nlinarith) hp]
  linarith

end RetainedSmallField
end CoreLean

end
