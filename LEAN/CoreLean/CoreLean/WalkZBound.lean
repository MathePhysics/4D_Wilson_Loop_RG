/-
`eq:domain-difference-values` of BALABAN_CORE.tex on the fine model (`a₀ = 1`): for a `0`-form `w` which vanishes
outside the Dirichlet domain `Ω_D^□` of the local sequence of `□`, and transports which at most double the norms,
`|(Z_□w)(z)| ≤ 32 sup{|w(z')|/a^□(z')² | z' in the local or the given block of z or a neighbour of z}`.

At a site of `Ω_D^□` the Laplacians of the two operators coincide (`a₀ = 1` in both), and `Z_□w` is the difference of the
constraint operators (`Zq_in`); outside it is the Laplacian plus the constraint operator of the given sequence
(`Zq_out`), and the neighbours of the site in `Ω_D^□` lie in the local layer `0` (`sc_cube_zero_bdry`).

* `ncon_norm_le`: `|(Q'^*𝖺Q'f)(x)| ≤ 4a_{j(x)}⁻² sup_{Δ(x)}|f|`;
* `lap_norm_le_of_zero`: `|Δ_𝐔w(x)| ≤ 16 sup_{x ± e_μ}|w|` when `w(x) = 0`;
* `Zq_in`, `Zq_out`, `sc_cube_le` (the layers of the local sequence are at most those of the given one),
  `sc_cube_zero_bdry`, `Zq_bound`.
-/
module

public import CoreLean.WalkDomDiff
public import CoreLean.WalkFactor
public import CoreLean.SFFarTerm
public import CoreLean.SFComponentsFine
public import CoreLean.LayerBonds2

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The constraint operator at a site**: `|(Q'^*𝖺Q'f)(x)| ≤ 4a_{j(x)}⁻² sup_{Δ(x)}|f|` when the transports of the
blocks and their inverses at most double the norms. -/
lemma ncon_norm_le (T : SeqDom)
    (W : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hW : ∀ y ∈ detB T.toDomSeq, ∀ x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (W y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (W y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (f : Site (SequenceAverages.N0 T) → Mat) (x : Site (SequenceAverages.N0 T)) {P : ℝ}
    (hP : ∀ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc (bc T.toDomSeq x)) (bc T.toDomSeq x), ‖f x'‖ ≤ P) :
    ‖Ncon T.toDomSeq W f x‖ ≤ 4 * (((T.L : ℝ) ^ (2 * (T.toDomSeq).sc x))⁻¹ * P) := by
  set y := bc T.toDomSeq x with hyd
  have hy : y ∈ detB T.toDomSeq := bc_mem_detB T x
  have hxB : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y := mem_blk_bc T x
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP x hxB)
  have hL : (0 : ℝ) < T.L := by exact_mod_cast T.Lpos
  have havg : ‖avgW T.toDomSeq W y f‖ ≤ 2 * P := by
    rw [avgW_blk T.toDomSeq W hy f, norm_smul]
    simp only [toDomSeq_L]
    have hsum : ‖∑ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Ad (W y x') (f x')‖ ≤
        ∑ _x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, 2 * P :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun x' hx' =>
        ((hW y hy x' hx') (f x')).1.trans (mul_le_mul_of_nonneg_left (hP x' hx') (by norm_num)))
    rw [Finset.sum_const, nsmul_eq_mul, card_Blk T hy] at hsum
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc ((T.L : ℝ) ^ (4 * (T.toDomSeq).sc y))⁻¹ *
          ‖∑ x' ∈ Blk T.toDomSeq ((T.toDomSeq).sc y) y, Ad (W y x') (f x')‖
        ≤ ((T.L : ℝ) ^ (4 * (T.toDomSeq).sc y))⁻¹ * ((T.L : ℝ) ^ (4 * (T.toDomSeq).sc y) * (2 * P)) := by
          gcongr
      _ = 2 * P := by field_simp
  have hA := (hW y hy x hxB (avgW T.toDomSeq W y f)).2
  have ha0 := aseq_pos one_pos (T.toDomSeq).L ((T.toDomSeq).sc x)
  have ha1 := aseq_le_one (T.toDomSeq).L ((T.toDomSeq).sc x)
  simp only [toDomSeq_L] at ha0 ha1
  unfold Ncon
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by simp only [toDomSeq_L]; positivity)]
  simp only [toDomSeq_L]
  have hinv : (0 : ℝ) ≤ ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc x))⁻¹ := by positivity
  calc aseq 1 T.L ((T.toDomSeq).sc x) * ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc x))⁻¹ *
        ‖Ad (W (bc T.toDomSeq x) x)⁻¹ (avgW T.toDomSeq W (bc T.toDomSeq x) f)‖
      ≤ 1 * ((T.L : ℝ) ^ (2 * (T.toDomSeq).sc x))⁻¹ * (2 * (2 * P)) := by
        gcongr
        exact hA.trans (mul_le_mul_of_nonneg_left havg (by norm_num))
    _ = 4 * (((T.L : ℝ) ^ (2 * (T.toDomSeq).sc x))⁻¹ * P) := by ring

/-- **The Laplacian at a site where the form vanishes**: `|Δ_𝐔w(x)| ≤ 16 sup_{x ± e_μ}|w|` when the parallel transports
and their inverses at most double the norms. -/
lemma lap_norm_le_of_zero {n : ℕ} [NeZero n] (U : Config N n)
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖) (w : Site n → Mat) (x : Site n)
    (hx : w x = 0) {P : ℝ} (hP : ∀ μ, ‖w (x + unit n μ)‖ ≤ P ∧ ‖w (x - unit n μ)‖ ≤ P) :
    ‖Ds1L a1 U (D0L a1 U w) x‖ ≤ 16 * P := by
  have h0 : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, Ad W 0 = 0 := fun W => by simp [Ad]
  have e : Ds1L a1 U (D0L a1 U w) x =
      ∑ μ, (-(Ad (U μ (x - unit n μ))⁻¹ (w (x - unit n μ))) - Ad (U μ x) (w (x + unit n μ))) := by
    show ∑ μ, Dbw a1 U μ (D0 a1 U w μ) x = _
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Dbw, D0, Dfw, Config.val, a1, Complex.ofReal_one, inv_one, one_smul, sub_add_cancel, hx,
      Bool.false_eq_true, ↓reduceIte, h0, sub_zero, zero_sub, Ad_neg]
  rw [e]
  have hterm : ∀ μ : Fin 4, ‖-(Ad (U μ (x - unit n μ))⁻¹ (w (x - unit n μ))) - Ad (U μ x) (w (x + unit n μ))‖ ≤
      4 * P := fun μ => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg]
    have h1 := ((hU μ (x - unit n μ) (w (x - unit n μ))).2).trans
      (mul_le_mul_of_nonneg_left (hP μ).2 (by norm_num))
    have h2 := ((hU μ x (w (x + unit n μ))).1).trans (mul_le_mul_of_nonneg_left (hP μ).1 (by norm_num))
    linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun μ _ => hterm μ).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; linarith

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **`Z_□w` at a site of `Ω_D^□`**: the difference of the constraint operators. -/
lemma Zq_in (U : Config N (SequenceAverages.N0 S)) (w : Site (SequenceAverages.N0 S) → Mat)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∈ cubeD (S := S) hM hR hq hme heM) :
    Zq hM hR hq hme heM U w x = Ncon S.toDomSeq (Wf S U) w x -
      Ncon (cubeT hM hR hq hme heM).toDomSeq (Wf (cubeT hM hR hq hme heM) U) w x := by
  have e1 : piD (N := N) (cubeD (S := S) hM hR hq hme heM)
      (DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) w) x =
      DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) w x :=
    (piD_apply (N := N) (n := SequenceAverages.N0 S) (cubeD (S := S) hM hR hq hme heM)
      (DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) w) x).trans (if_pos hx)
  have h1 := congrFun (DeltaS_eq S.toDomSeq U (Wf S U) w) x
  have h2 := congrFun (DeltaS_eq (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) w) x
  unfold Zq
  rw [e1, h1, h2]
  simp only [Pi.add_apply]
  exact add_sub_add_left_eq_sub _ _ _

/-- **`Z_□w` at a site outside `Ω_D^□`**: the Laplacian plus the constraint operator of the given sequence. -/
lemma Zq_out (U : Config N (SequenceAverages.N0 S)) (w : Site (SequenceAverages.N0 S) → Mat)
    {x : Site (SequenceAverages.N0 S)} (hx : x ∉ cubeD (S := S) hM hR hq hme heM) :
    Zq hM hR hq hme heM U w x = Ds1L a1 U (D0L a1 U w) x + Ncon S.toDomSeq (Wf S U) w x := by
  have e1 : piD (N := N) (cubeD (S := S) hM hR hq hme heM)
      (DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) w) x = 0 :=
    (piD_apply (N := N) (n := SequenceAverages.N0 S) (cubeD (S := S) hM hR hq hme heM)
      (DeltaS (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) w) x).trans (if_neg hx)
  have h1 := congrFun (DeltaS_eq S.toDomSeq U (Wf S U) w) x
  unfold Zq
  rw [e1, sub_zero, h1, Pi.add_apply]

/-- **The layers of the local sequence are at most those of the given one.** -/
lemma sc_cube_le (x : Site (SequenceAverages.N0 S)) :
    (cubeT hM hR hq hme heM).toDomSeq.sc x ≤ (S.toDomSeq).sc x := by
  have h : x ∈ (cubeT hM hR hq hme heM).toDomSeq.Ω ((cubeT hM hR hq hme heM).toDomSeq.sc x) :=
    (cubeT hM hR hq hme heM).toDomSeq.mem_sc x
  exact ((S.toDomSeq).mem_iff x _).1 (Ωl_subset hM hR hme heM hq (r := 0) (by norm_num) _ h)

/-- **A site of `Ω_D^□` within `a₀` of its complement lies in the local layer `0`.** -/
lemma sc_cube_zero_bdry {z' : Site (SequenceAverages.N0 S)}
    (hfar : (cubeLoc hM hR hme heM (r := 0) hq).ρ 0 - sp S.L S.k 0 < dist (S.ef z') (cubeC hM hR (q := q))) :
    (cubeT hM hR hq hme heM).toDomSeq.sc z' = 0 := by
  by_contra hne
  set D := cubeLoc hM hR hme heM (r := 0) hq with hD
  have h1 : z' ∈ (cubeT hM hR hq hme heM).toDomSeq.Ω 1 :=
    ((cubeT hM hR hq hme heM).toDomSeq.mem_iff z' 1).2 (by omega)
  have h2 : S.ef z' ∈ D.tgt 1 := D.Ωl_subset_tgt one_ne_zero h1
  have hc : D.c = cubeC hM hR (q := q) := rfl
  have hj : D.j = (q.1 : ℕ) := rfl
  have hρn : ∀ n, D.ρ n = (5 + ((0 : ℕ) : ℝ)) * sM S q.1 +
      2 * ((S.L ^ e : ℕ) : ℝ) * ∑ i ∈ Finset.Ico n (q.1 : ℕ), sp S.L S.k i := fun n => rfl
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos 0
  have hLe : (1 : ℝ) ≤ ((S.L ^ e : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
  rw [← hc] at hfar
  rcases Nat.eq_zero_or_pos (q.1 : ℕ) with hq0 | hq0
  · -- `j = 0`: `Ω_1(□) ⊂ □̃^3`, at the distance `Ma₀` inside the ball of the radius `ρ₀ = 5Ma₀`
    have hj1 : D.j + 1 = 1 := by rw [hj, hq0]
    rw [← hj1, D.tgt_succ] at h2
    have hb := Metric.mem_closedBall.1 h2.1
    have hρ1 : D.ρ1 = (4 + ((0 : ℕ) : ℝ)) * sM S q.1 := rfl
    have hρ0 : D.ρ 0 = (5 + ((0 : ℕ) : ℝ)) * sM S q.1 := by
      rw [hρn 0, hq0, Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    have hsM : sp S.L S.k 0 ≤ sM S q.1 := by
      rw [hq0]
      have : (1 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ S.Lpos
      unfold sM; nlinarith
    rw [hρ1] at hb
    rw [hρ0] at hfar
    push_cast at hb hfar
    linarith
  · -- `j ≥ 1`: `Ω_1(□)` lies in the ball of the radius `ρ₁ = ρ₀ - 2R₀M₀a₀`
    have hball : dist (S.ef z') D.c ≤ D.ρ 1 := by
      rcases Nat.lt_or_ge 1 D.j with h | h
      · rw [D.tgt_lt h] at h2; exact Metric.mem_closedBall.1 h2
      · have h1j : D.j = 1 := by omega
        rw [← h1j, D.tgt_eq] at h2
        rw [← h1j]; exact Metric.mem_closedBall.1 h2.1
    have hsplit : D.ρ 0 = D.ρ 1 + 2 * ((S.L ^ e : ℕ) : ℝ) * sp S.L S.k 0 := by
      rw [hρn 0, hρn 1, Finset.sum_eq_sum_Ico_succ_bot hq0]; ring
    nlinarith

include hq in
/-- **`eq:domain-difference-values`**: for `w` vanishing outside `Ω_D^□`, with `|w(z')| ≤ a^□(z')²P` at the sites of the
given and of the local block of `z` and at its neighbours, `|(Z_□w)(z)| ≤ 32P`. -/
theorem Zq_bound [NeZero N] (U : Config N (SequenceAverages.N0 S))
    (hU : ∀ μ x (Z : Mat), ‖Ad (U μ x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWS : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ Z : Mat,
      ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hWT : ∀ y ∈ detB (cubeT hM hR hq hme heM).toDomSeq,
      ∀ x ∈ Blk (cubeT hM hR hq hme heM).toDomSeq ((cubeT hM hR hq hme heM).toDomSeq.sc y) y, ∀ Z : Mat,
      ‖Ad (Wf (cubeT hM hR hq hme heM) U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf (cubeT hM hR hq hme heM) U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (w : Site (SequenceAverages.N0 S) → Mat) (hw : ∀ z, z ∉ cubeD (S := S) hM hR hq hme heM → w z = 0)
    (z : Site (SequenceAverages.N0 S)) {P : ℝ} (hP0 : 0 ≤ P)
    (hPS : ∀ z' ∈ Blk S.toDomSeq ((S.toDomSeq).sc (bc S.toDomSeq z)) (bc S.toDomSeq z),
      ‖w z'‖ ≤ (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') * P)
    (hPT : ∀ z' ∈ Blk (cubeT hM hR hq hme heM).toDomSeq ((cubeT hM hR hq hme heM).toDomSeq.sc
        (bc (cubeT hM hR hq hme heM).toDomSeq z)) (bc (cubeT hM hR hq hme heM).toDomSeq z),
      ‖w z'‖ ≤ (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') * P)
    (hPn : ∀ μ, ‖w (z + unit _ μ)‖ ≤ (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc (z + unit _ μ)) * P ∧
      ‖w (z - unit _ μ)‖ ≤ (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc (z - unit _ μ)) * P) :
    ‖Zq hM hR hq hme heM U w z‖ ≤ 32 * P := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hLp : (0 : ℝ) < S.L := by linarith
  -- the constraint operator of the given sequence
  have hNS : ‖Ncon S.toDomSeq (Wf S U) w z‖ ≤ 4 * P := by
    have h := ncon_norm_le S (Wf S U) hWS w z (P := (S.L : ℝ) ^ (2 * (S.toDomSeq).sc z) * P) fun z' hz' => by
      refine (hPS z' hz').trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 ?_) hP0)
      have h1 := sc_cube_le hM hR hq hme heM z'
      have h2 := sc_of_mem_blk S (bc_mem_detB S z) hz'
      rw [sc_bc] at h2
      omega
    refine h.trans (le_of_eq ?_)
    field_simp
  -- the constraint operator of the local sequence
  have hNT : ‖Ncon (cubeT hM hR hq hme heM).toDomSeq (Wf (cubeT hM hR hq hme heM) U) w z‖ ≤ 4 * P := by
    have h := ncon_norm_le (cubeT hM hR hq hme heM) (Wf (cubeT hM hR hq hme heM) U) hWT w z
      (P := (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z) * P) fun z' hz' => by
      refine (hPT z' hz').trans (le_of_eq ?_)
      have h2 := sc_of_mem_blk (cubeT hM hR hq hme heM) (bc_mem_detB (cubeT hM hR hq hme heM) z) hz'
      have h2' := h2.trans (sc_bc (cubeT hM hR hq hme heM).toDomSeq z)
      exact congrArg (fun k => (S.L : ℝ) ^ (2 * k) * P) h2'
    have hLT : (cubeT hM hR hq hme heM).L = S.L := rfl
    rw [hLT] at h
    refine h.trans (le_of_eq ?_)
    field_simp
  by_cases hz : z ∈ cubeD (S := S) hM hR hq hme heM
  · rw [Zq_in hM hR hq hme heM U w hz]
    refine (norm_sub_le _ _).trans ?_
    linarith
  · rw [Zq_out hM hR hq hme heM U w hz]
    refine (norm_add_le _ _).trans ?_
    -- the neighbours of `z` in `Ω_D^□` lie in the local layer `0`
    have hfar : (cubeLoc hM hR hme heM (r := 0) hq).ρ 0 < dist (S.ef z) (cubeC hM hR (q := q)) :=
      lt_of_not_ge hz
    have hnb : ∀ z' : Site (SequenceAverages.N0 S), dist (S.ef z) (S.ef z') ≤ sp S.L S.k 0 →
        ‖w z'‖ ≤ (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') * P → ‖w z'‖ ≤ P := by
      intro z' hd hb
      by_cases hz' : z' ∈ cubeD (S := S) hM hR hq hme heM
      · have h0 := sc_cube_zero_bdry hM hR hq hme heM (z' := z') (by
          have := dist_triangle (S.ef z) (S.ef z') (cubeC hM hR (q := q))
          linarith)
        rw [h0, mul_zero, pow_zero, one_mul] at hb
        exact hb
      · rw [hw z' hz', norm_zero]; exact hP0
    have hLap := lap_norm_le_of_zero U hU w z (hw z hz) (P := P) fun μ => by
      refine ⟨hnb _ ?_ (hPn μ).1, hnb _ ?_ (hPn μ).2⟩
      · rw [ef_add_unit S z μ]; exact S.dist_bend 0 _ μ
      · have e : S.ef z = S.bend 0 (S.ef (z - unit _ μ)) μ := by
          rw [← ef_add_unit S (z - unit _ μ) μ, sub_add_cancel]
        rw [e, dist_comm]; exact S.dist_bend 0 _ μ
    linarith
