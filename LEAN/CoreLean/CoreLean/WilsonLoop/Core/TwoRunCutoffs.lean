module

public import CoreLean.WilsonLoop.Core.TwoRunLocalMaps
public import CoreLean.DivergenceFactorCut
import CoreLean.LocalUnitsProof
import CoreLean.WilsonLoop.Core.RegularAverageSource
import CoreLean.WilsonLoop.Core.TwoRunPlaquettesNear

/-!
# The cutoffs of a cube in two runs

The local factors of the walks of two runs carry the squares `h²_□` of the partition of unity.
This file compares them with the maps `Π = Q₁, Q'₁, 𝓛ᵀ` between the runs (Supplement
`lem:two-run-one-cube`(b), (i)): on the torus, all cubes have the size `s = M_w a_n`, which is large
against the spacing `a₀` of run A.

## Main statements

* `TwoRunWalkSetting.exists_abs_h2D_sub_le`, `exists_abs_h2D_second_sub_le`: `h²_□` varies by
  `O(|z - z'| / s)`, and its second differences are `O((a₀/s)²)` for the spacing of run B.
* `TwoRunWalkSetting.exists_abs_h2D_quotient_sub_le`: its difference quotients in the two runs.
* `TwoRunWalkSetting.IsAdmissible.plaqBoundHS_near_centre`: the plaquettes near `□` are small.
* `TwoRunWalkSetting.blockNorm_le_near`: the blocks which a site near `□̃^r` reads are blocks of
  `□̃^{r+1}`.
* `exists_norm_commutator_h2D_le`: `[Π, h²_□]` is `O(a₀/a_n)`, and it vanishes off `□̃⁰`.

## References

* Supplement `lem:two-run-one-cube`(b), (i), `def:two-run-families`.
* Core `lem:partition-of-unity`, `def:walk-cubes`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies BlockHolonomies

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace TwoRunWalkSetting

variable {W : TwoRunWalkSetting N}

/-! ### Sizes -/

/-- The size of the cubes is positive. -/
theorem sM_pos (W : TwoRunWalkSetting N) : 0 < sM W.A W.n :=
  mul_pos (by exact_mod_cast Nat.pow_pos W.A.Lpos) (SeqDom.sp_pos W.A.Lpos _)

/-- `12 a_n ≤ M_w a_n`. -/
theorem twelve_mul_sp_le_sM (W : TwoRunWalkSetting N) :
    12 * sp W.A.L W.A.k W.n ≤ sM W.A W.n :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast W.hM) (SeqDom.sp_pos W.A.Lpos _).le

/-- `L a₀ ≤ a_n`, as `n ≥ 1`. -/
theorem L_mul_a0_le_sp (W : TwoRunWalkSetting N) :
    (W.A.L : ℝ) * a0 W.A ≤ sp W.A.L W.A.k W.n := by
  refine mul_le_mul_of_nonneg_right ?_ (a0_pos W.A).le
  exact le_self_pow₀ (by exact_mod_cast W.A.Lpos) (by have := W.torus.one_le; omega)

/-- `28 a₀ ≤ a_n` for `L ≥ 28`. -/
theorem mul_a0_le_sp (hL : 28 ≤ W.A.L) : 28 * a0 W.A ≤ sp W.A.L W.A.k W.n :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast hL) (a0_pos W.A).le).trans W.L_mul_a0_le_sp

/-- `a₀ / (M_w a_n) ≤ a₀ / a_n`. -/
theorem a0_div_sM_le_gain (W : TwoRunWalkSetting N) : a0 W.A / sM W.A W.n ≤ W.gain := by
  have h := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
  exact div_le_div_of_nonneg_left (a0_pos W.A).le h
    (by linarith [W.twelve_mul_sp_le_sM])

/-- The Hölder factor of a distance of `t` spacings of run A, with `t ≥ 1`. -/
theorem rpow_mul_gain_le (W : TwoRunWalkSetting N) {t β : ℝ} (ht : 1 ≤ t) (hβ' : β ≤ 1) :
    (t * W.gain) ^ β ≤ t * W.gain ^ β := by
  rw [Real.mul_rpow (by linarith) W.gain_pos.le]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le ht hβ').trans_eq (Real.rpow_one t))
    (Real.rpow_nonneg W.gain_pos.le _)

/-- `a₀/a_n ≤ (a₀/a_n)^β` for `β ≤ 1`. -/
theorem gain_le_rpow (W : TwoRunWalkSetting N) {β : ℝ} (hβ : β ≤ 1) : W.gain ≤ W.gain ^ β := by
  conv_lhs => rw [← Real.rpow_one W.gain]
  exact Real.rpow_le_rpow_of_exponent_ge W.gain_pos W.gain_le_one hβ

/-! ### The cube in the two runs -/

section Cube

variable {q : DCube W.hD} {q' : DCube W.hD'}

/-- The centre of the cube `□` of run A. -/
abbrev centre (q : DCube W.hD) : Tor (ellT W.A.L W.A.mT) := cubeC (S := W.A) W.hM W.hR (q := q.1)

/-- The sites of `□̃^r` in run A. -/
theorem mem_enl_iff {r : ℕ} {x : Site (SequenceAverages.N0 W.A)} :
    x ∈ enl q.1 r ↔ dist (W.A.ef x) (centre q) ≤ (r + 1) * sM W.A W.n := by
  rw [← W.torus.scale_eq q.2]
  rfl

/-- The sites of `□̃^r` in run B, by the centre in run A. -/
theorem mem_enl_fine_iff (hq : IsSameCube W.sh q.1 q'.1) {r : ℕ}
    {z : Site (SequenceAverages.N0 W.sh.fine)} :
    z ∈ enl q'.1 r ↔
      dist (W.sh.fine.ef z) (centre q) ≤ (r + 1) * sM W.A W.n := by
  rw [hq.mem_enl_iff, W.torus.scale_eq q.2]

/-- `0 ≤ h²_□ ≤ 1`. -/
theorem abs_h2D_le_one (q' : DCube W.hD') (z : Site (SequenceAverages.N0 W.sh.fine)) :
    |h2D W.hD' q'.1 z| ≤ 1 := by
  have h := (toDomainsDirichlet W.sh.fine W.hM' W.hR' W.hD').pu_mem q'.1 (WalkBridge.lift _ z)
  exact (abs_of_nonneg (sq_nonneg _)).trans_le (pow_le_one₀ h.1 h.2)

/-- **The functions `h²_□` of the two runs agree** at the sites of run A (Supplement
`lem:two-run-calculus`(ii)). -/
theorem h2D_fineBase (hq : IsSameCube W.sh q.1 q'.1) (x : Site (SequenceAverages.N0 W.A)) :
    h2D W.hD' q'.1 (W.sh.fineBase x) = h2D W.hD q.1 x :=
  congrArg (· ^ 2) (W.torus.hWDir_eq (hD := W.hD) (hD' := W.hD') hq (W.sh.ef_fineBase x))

/-- `h²_□` vanishes near the sites of run A outside `□̃⁰`: within `20a₀`. -/
theorem h2D_eq_zero_of_dist_le (hL : 28 ≤ W.A.L) (hq : IsSameCube W.sh q.1 q'.1)
    {x : Site (SequenceAverages.N0 W.A)} (hx : x ∉ enl q.1 0)
    {z : Site (SequenceAverages.N0 W.sh.fine)}
    (hz : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 20 * a0 W.A) : h2D W.hD' q'.1 z = 0 := by
  by_contra h0
  have h0' : hWDir W.sh.fine W.hM' W.hR' W.hD' q'.1 z ≠ 0 := fun h ↦ h0 (by simp [h2D, h])
  have h₁ := dist_lt_of_hW_ne W.hM' W.hR' (q := q'.1) (dir_cutoff_ne_zero W.hM' W.hR' W.hD' h0')
  have hs : sM W.sh.fine q'.1.1 = sM W.A W.n := by
    rw [W.torus.scale_fine_eq q'.2]
    exact congrArg (((W.A.L ^ W.A.mM : ℕ) : ℝ) * ·) (W.A.sp_shift W.n)
  rw [hs, hq.2] at h₁
  apply hx
  rw [mem_enl_iff]
  have h₂ := dist_triangle_left (W.A.ef x) (centre q) (W.sh.fine.ef z)
  have h₃ := W.twelve_mul_sp_le_sM
  have h₄ := W.mul_a0_le_sp hL
  have h₅ := a0_pos W.A
  push_cast
  linarith

/-- `h²_□` of run A vanishes outside `□̃⁰`. -/
theorem h2D_eq_zero (hL : 28 ≤ W.A.L) (hq : IsSameCube W.sh q.1 q'.1)
    {x : Site (SequenceAverages.N0 W.A)} (hx : x ∉ enl q.1 0) : h2D W.hD q.1 x = 0 := by
  rw [← h2D_fineBase hq]
  exact h2D_eq_zero_of_dist_le hL hq hx (by
    rw [W.sh.ef_fineBase, dist_self]; exact mul_nonneg (by norm_num) (a0_pos W.A).le)

/-- The sites of run B near a site of `□̃^r`. -/
theorem mem_enl_fine_of_dist_le (hL : 28 ≤ W.A.L) (hq : IsSameCube W.sh q.1 q'.1) {r : ℕ}
    {x : Site (SequenceAverages.N0 W.A)} (hx : x ∈ enl q.1 r)
    {z : Site (SequenceAverages.N0 W.sh.fine)}
    (hz : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 20 * a0 W.A) : z ∈ enl q'.1 (r + 1) := by
  rw [mem_enl_iff] at hx
  rw [mem_enl_fine_iff hq]
  have h₂ := dist_triangle (W.sh.fine.ef z) (W.A.ef x) (centre q)
  have h₃ := W.twelve_mul_sp_le_sM
  have h₄ := W.mul_a0_le_sp hL
  have h₅ := a0_pos W.A
  push_cast at hx ⊢
  linarith

/-- **The blocks read near a site of `□̃^r`** are blocks of `□̃^{r+1}` (Supplement
`lem:two-run-one-cube`): the form in which `SeqDom.IsFull.norm_apply_le_of_blockNorm` uses the block
norms. -/
theorem blockNorm_le_near {p : Bp W.sh.fine → Prop} {r : ℕ} (hL : 28 ≤ W.A.L)
    (hq : IsSameCube W.sh q.1 q'.1) (hp : ∀ z : Bp W.sh.fine, z.1 ∈ enl q'.1 (r + 1) → p z)
    {x : Site (SequenceAverages.N0 W.A)} (hx : x ∈ enl q.1 r) (z : Bp W.sh.fine)
    (hz : Blocks.dinf z.1 (W.sh.fineBase x) ≤ 20 * W.A.L + W.sh.fine.L ^ (W.n + 1)) : p z := by
  refine hp z ?_
  rw [mem_enl_iff] at hx
  rw [mem_enl_fine_iff hq]
  have h₁ : dist (W.sh.fine.ef z.1) (W.A.ef x) ≤ 20 * a0 W.A + sp W.A.L W.A.k W.n := by
    rw [W.sh.dist_fine_ef_ef]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hz) (a0_pos W.sh.fine).le).trans_eq ?_
    have e : sp W.A.L W.A.k W.n = (W.A.L : ℝ) ^ W.n * a0 W.A := rfl
    rw [e, ← W.sh.L_mul_a0_fine, show W.sh.fine.L = W.A.L from rfl]
    push_cast
    ring
  have h₂ := dist_triangle (W.sh.fine.ef z.1) (W.A.ef x) (centre q)
  have h₃ := W.twelve_mul_sp_le_sM
  have h₄ := W.mul_a0_le_sp hL
  have h₅ := a0_pos W.A
  push_cast at hx ⊢
  linarith

end Cube

/-! ### The variation of the cutoffs -/

/-- The second difference of a square, for four numbers of `[0, 1]`. -/
private theorem abs_sq_second_sub_le {a b c d e σ : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) (hca : |c - a| ≤ e) (hba : |b - a| ≤ e)
    (hσ : |d - c - b + a| ≤ σ) : |d ^ 2 - c ^ 2 - b ^ 2 + a ^ 2| ≤ 3 * σ + 2 * e ^ 2 := by
  have e₁ : d ^ 2 - c ^ 2 - b ^ 2 + a ^ 2 =
      (b - a) * (d - c - b + a) + 2 * ((b - a) * (c - a)) + (d - c - b + a) * (d + c) := by ring
  have h₁ : |b - a| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have h₂ : |d + c| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hσ₀ := (abs_nonneg _).trans hσ
  have he₀ := (abs_nonneg _).trans hca
  rw [e₁]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
  have k₁ := mul_le_mul h₁ hσ (abs_nonneg _) zero_le_one
  have k₂ := mul_le_mul hba hca (abs_nonneg _) he₀
  have k₃ := mul_le_mul hσ h₂ (abs_nonneg _) hσ₀
  nlinarith

/-- **`h²_□` varies by `O(|z - z'| / s)`** (Core `lem:partition-of-unity`(ii)), with a constant
which depends on `L` only. -/
theorem exists_abs_h2D_sub_le (L : ℕ) : ∃ K > 0, ∀ {N : ℕ} (W : TwoRunWalkSetting N), W.A.L = L →
    ∀ (q' : DCube W.hD') (z z' : Site (SequenceAverages.N0 W.sh.fine)) {t : ℝ},
      dist (W.sh.fine.ef z) (W.sh.fine.ef z') ≤ t * a0 W.A →
      |h2D W.hD' q'.1 z - h2D W.hD' q'.1 z'| ≤ K * (t * (a0 W.A / sM W.A W.n)) := by
  obtain ⟨C, hC₀, hC⟩ := PartitionUnity.prof_lip
  refine ⟨2 * (776 * max C 3 * L + 3), by positivity, ?_⟩
  rintro N W rfl q' z z' t ht
  have hs : sM W.sh.fine q'.1.1 = sM W.A W.n := by
    rw [W.torus.scale_fine_eq q'.2]
    exact congrArg (((W.A.L ^ W.A.mM : ℕ) : ℝ) * ·) (W.A.sp_shift W.n)
  have h := hWDir_lip W.sh.fine W.hM' W.hR' W.hD' hC₀ hC q'.1 z z'
  rw [show (toScales W.sh.fine W.hM' W.hR').s q'.1.1 = sM W.A W.n from hs,
    show (Blocks.dinf z z' : ℝ) * eta W.sh.fine.L W.sh.fine.k =
      dist (W.sh.fine.ef z) (W.sh.fine.ef z') from (dist_ef_eq ..).symm] at h
  have h₁ : ∀ z, 0 ≤ hWDir W.sh.fine W.hM' W.hR' W.hD' q'.1 z ∧
      hWDir W.sh.fine W.hM' W.hR' W.hD' q'.1 z ≤ 1 := fun z ↦
    (toDomainsDirichlet W.sh.fine W.hM' W.hR' W.hD').pu_mem q'.1 (WalkBridge.lift _ z)
  have h₂ := h₁ z
  have h₃ := h₁ z'
  have hsp := W.sM_pos
  have e : h2D W.hD' q'.1 z - h2D W.hD' q'.1 z' =
      (hWDir W.sh.fine W.hM' W.hR' W.hD' q'.1 z - hWDir W.sh.fine W.hM' W.hR' W.hD' q'.1 z') *
        (hWDir W.sh.fine W.hM' W.hR' W.hD' q'.1 z + hWDir W.sh.fine W.hM' W.hR' W.hD' q'.1 z') := by
    simp only [h2D]; ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg h₂.1 h₃.1)]
  calc _ ≤ (776 * max C 3 * W.A.L + 3) / sM W.A W.n * (t * a0 W.A) * 2 := by
        refine mul_le_mul (h.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
          (by linarith) (add_nonneg h₂.1 h₃.1) ?_
        exact mul_nonneg (by positivity) (dist_nonneg.trans ht)
    _ = _ := by ring

/-- **The second differences of `h²_□`** (Core `lem:partition-of-unity`(ii)) along the bonds of run
B are `O((a₀/s)²)`, with a constant which depends on `L` only. -/
theorem exists_abs_h2D_second_sub_le (L : ℕ) : ∃ K > 0, ∀ {N : ℕ} (W : TwoRunWalkSetting N),
    W.A.L = L → ∀ (q' : DCube W.hD') (z : Site (SequenceAverages.N0 W.sh.fine)) (κ μ : Fin 4),
      |h2D W.hD' q'.1 (z + unit _ κ + unit _ μ) - h2D W.hD' q'.1 (z + unit _ κ) -
          h2D W.hD' q'.1 (z + unit _ μ) + h2D W.hD' q'.1 z| ≤
        K * (a0 W.sh.fine / sM W.A W.n) ^ 2 := by
  obtain ⟨C₁, hC₁₀, hC₁⟩ := PartitionUnity.prof_lip
  obtain ⟨C₂, hC₂₀, hC₂⟩ := PartitionUnity.prof_second
  refine ⟨3 * ((1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * L ^ 2) +
    2 * (776 * max C₁ 3 * L + 3) ^ 2, by positivity, ?_⟩
  rintro N W rfl q' z κ μ
  have hs : sM W.sh.fine q'.1.1 = sM W.A W.n := by
    rw [W.torus.scale_fine_eq q'.2]
    exact congrArg (((W.A.L ^ W.A.mM : ℕ) : ℝ) * ·) (W.A.sp_shift W.n)
  have hsp := W.sM_pos
  have h₂ := hWDir_second_sh W.hD' hC₁₀ hC₁ hC₂₀ hC₂ q'.1 (x := z)
    (by rw [W.ΩD_eq]; trivial) true κ true μ
  simp only [add_sh_true] at h₂
  rw [hs] at h₂
  have h₁ (κ : Fin 4) :
      |hWDir W.sh.fine W.hM' W.hR' W.hD' q'.1 (z + unit _ κ) -
        hWDir W.sh.fine W.hM' W.hR' W.hD' q'.1 z| ≤
        (776 * max C₁ 3 * W.A.L + 3) * (a0 W.sh.fine / sM W.A W.n) := by
    have h := hWDir_lip W.sh.fine W.hM' W.hR' W.hD' hC₁₀ hC₁ q'.1 (z + unit _ κ) z
    rw [show (toScales W.sh.fine W.hM' W.hR').s q'.1.1 = sM W.A W.n from hs,
      show (Blocks.dinf (z + unit _ κ) z : ℝ) * eta W.sh.fine.L W.sh.fine.k =
        dist (W.sh.fine.ef (z + unit _ κ)) (W.sh.fine.ef z) from (dist_ef_eq ..).symm] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (dist_ef_add_unit z κ)
      (div_nonneg (by positivity) hsp.le)).trans_eq ?_)
    change (776 * max C₁ 3 * (W.A.L : ℝ) + 3) / _ * _ = _
    ring
  have h₀ (z) : 0 ≤ hWDir W.sh.fine W.hM' W.hR' W.hD' q'.1 z ∧
      hWDir W.sh.fine W.hM' W.hR' W.hD' q'.1 z ≤ 1 :=
    (toDomainsDirichlet W.sh.fine W.hM' W.hR' W.hD').pu_mem q'.1 (WalkBridge.lift _ z)
  refine (abs_sq_second_sub_le (h₀ _) (h₀ _) (h₀ _) (h₀ _) (h₁ κ) (h₁ μ) h₂).trans_eq ?_
  ring

/-- A function on `ℕ` with small second differences is nearly affine. -/
private theorem abs_sub_sub_mul_le {f : ℕ → ℝ} {s : ℝ}
    (h : ∀ i, |f (i + 2) - 2 * f (i + 1) + f i| ≤ s) (m : ℕ) :
    |f m - f 0 - m * (f 1 - f 0)| ≤ (m : ℝ) ^ 2 * s := by
  have hs := (abs_nonneg _).trans (h 0)
  have h₁ (i : ℕ) : |f (i + 1) - f i - (f 1 - f 0)| ≤ i * s := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : f (i + 1 + 1) - f (i + 1) - (f 1 - f 0) =
          (f (i + 2) - 2 * f (i + 1) + f i) + (f (i + 1) - f i - (f 1 - f 0)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ((add_le_add (h i) ih).trans_eq ?_)
      push_cast
      ring
  induction m with
  | zero => simp
  | succ m ih =>
    have e : f (m + 1) - f 0 - ((m + 1 : ℕ) : ℝ) * (f 1 - f 0) =
        (f m - f 0 - m * (f 1 - f 0)) + (f (m + 1) - f m - (f 1 - f 0)) := by push_cast; ring
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add ih (h₁ m)).trans ?_)
    push_cast
    nlinarith [mul_nonneg (m.cast_nonneg : (0 : ℝ) ≤ m) hs]

/-- **The difference quotients of `h²_□` at the spacings of the two runs** (Supplement
`lem:two-run-one-cube`(i)), along the bond of run A from a site `x`. -/
theorem exists_abs_h2D_quotient_sub_le (L : ℕ) : ∃ K > 0, ∀ {N : ℕ} (W : TwoRunWalkSetting N),
    W.A.L = L → ∀ {q : DCube W.hD} {q' : DCube W.hD'}, IsSameCube W.sh q.1 q'.1 →
    ∀ (x : Site (SequenceAverages.N0 W.A)) (μ : Fin 4),
      |h2D W.hD q.1 (x + unit _ μ) - h2D W.hD q.1 x| ≤ K * (a0 W.A / sM W.A W.n) ∧
      |h2D W.hD' q'.1 (W.sh.fineBase x + unit _ μ) - h2D W.hD q.1 (x + unit _ μ)| ≤
        K * (a0 W.A / sM W.A W.n) ∧
      |(a0 W.sh.fine)⁻¹ * (h2D W.hD' q'.1 (W.sh.fineBase x + unit _ μ) - h2D W.hD q.1 x) -
          (a0 W.A)⁻¹ * (h2D W.hD q.1 (x + unit _ μ) - h2D W.hD q.1 x)| ≤
        K * (a0 W.A / sM W.A W.n ^ 2) := by
  obtain ⟨K₁, hK₁, hosc⟩ := exists_abs_h2D_sub_le L
  obtain ⟨K₂, hK₂, hsec⟩ := exists_abs_h2D_second_sub_le L
  refine ⟨2 * K₁ + K₂, by positivity, ?_⟩
  rintro N W rfl q q' hq x μ
  have ha := a0_pos W.A
  have haB := a0_pos W.sh.fine
  have hs := W.sM_pos
  have hLa := W.sh.L_mul_a0_fine
  have hL₀ : (0 : ℝ) < W.A.L := by exact_mod_cast W.A.Lpos
  have hψ : h2D W.hD' q'.1 (W.sh.fineBase (x + unit _ μ)) = h2D W.hD q.1 (x + unit _ μ) :=
    h2D_fineBase hq _
  have hψ₀ : h2D W.hD' q'.1 (W.sh.fineBase x) = h2D W.hD q.1 x := h2D_fineBase hq _
  have hr : 0 < a0 W.A / sM W.A W.n := div_pos ha hs
  have hr₂ : 0 < a0 W.A / sM W.A W.n ^ 2 := by positivity
  set φ := h2D W.hD' q'.1
  set ψ := h2D W.hD q.1
  set x₀ := W.sh.fineBase x
  refine ⟨?_, ?_, ?_⟩
  · have h := hosc W rfl q' (W.sh.fineBase (x + unit _ μ)) x₀ (t := 1) (by
      rw [W.sh.ef_fineBase, W.sh.ef_fineBase, one_mul]
      exact dist_ef_add_unit x μ)
    rw [h2D_fineBase hq, h2D_fineBase hq, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)
  · rw [← hψ]
    refine (hosc W rfl q' _ _ (t := 2) ?_).trans ?_
    · have h₁ := dist_ef_add_unit x₀ μ
      have h₂ := dist_ef_add_unit x μ
      have h₃ := dist_triangle_right (W.sh.fine.ef (x₀ + unit _ μ)) (W.A.ef (x + unit _ μ))
        (W.A.ef x)
      have := W.sh.a0_fine_le_a0
      rw [W.sh.ef_fineBase] at h₁ ⊢
      linarith
    · nlinarith
  -- the bond of run A consists of `L` bonds of run B
  have hcp : W.sh.fineBase (x + unit _ μ) = x₀ + W.A.L • unit _ μ := by
    rw [W.sh.fineBase_add_unit]
    have h := LatticePaths.ofs_add_single x₀ 0 μ (W.A.L : ℤ)
    rw [zero_add, LatticePaths.ofs_zero, natCast_zsmul] at h
    rw [← h, L_eq W.A]
    rfl
  have hδ : |φ (x₀ + W.A.L • unit _ μ) - φ x₀ - W.A.L * (φ (x₀ + unit _ μ) - φ x₀)| ≤
      (W.A.L : ℝ) ^ 2 * (K₂ * (a0 W.sh.fine / sM W.A W.n) ^ 2) := by
    have h := abs_sub_sub_mul_le (f := fun i ↦ φ (x₀ + i • unit _ μ))
      (s := K₂ * (a0 W.sh.fine / sM W.A W.n) ^ 2) (fun i ↦ ?_) W.A.L
    · simpa using h
    · have h := hsec W rfl q' (x₀ + i • unit _ μ) μ μ
      have e₁ : x₀ + i • unit _ μ + unit _ μ = x₀ + (i + 1) • unit _ μ := by
        rw [add_smul, one_smul, add_assoc]
      have e₂ : x₀ + (i + 1) • unit _ μ + unit _ μ = x₀ + (i + 2) • unit _ μ := by
        rw [add_smul, add_smul, one_smul, two_smul]; abel
      rw [e₁, e₂] at h
      refine (congrArg abs ?_).trans_le h
      ring
  rw [← hcp, hψ, hψ₀] at hδ
  have e : (a0 W.sh.fine)⁻¹ * (φ (x₀ + unit _ μ) - ψ x) -
      (a0 W.A)⁻¹ * (ψ (x + unit _ μ) - ψ x) =
      -((a0 W.A)⁻¹ * (ψ (x + unit _ μ) - ψ x - W.A.L * (φ (x₀ + unit _ μ) - ψ x))) := by
    rw [← hLa]
    field_simp
    ring
  rw [e, abs_neg, abs_mul, abs_of_pos (inv_pos.2 ha)]
  refine (mul_le_mul_of_nonneg_left hδ (inv_pos.2 ha).le).trans ?_
  calc _ = K₂ * (a0 W.A / sM W.A W.n ^ 2) := by rw [← hLa]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hr₂.le

/-! ### The plaquettes and the commutators near the cube -/

variable [NeZero N] {G : GaugeGroup N}

/-- **The plaquettes of run B near `□`** (Supplement `lem:two-run-one-cube`): within `20a₀` of a
site of `□̃⁵` they are at most `10 c_□ (a₀/a_n)²`. -/
theorem IsAdmissible.plaqBoundHS_near_centre {L RW RX m₀ e₀ mM : ℕ} {β cc cE γ : ℝ}
    (hW : W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ) (hL : 28 ≤ W.A.L) (hcc₀ : 0 ≤ cc)
    (hcc : cc ≤ 1 / (5120 * Real.sqrt N)) {q : DCube W.hD} {q' : DCube W.hD'}
    (hq : IsSameCube W.sh q.1 q'.1) (hY : enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y)
    {x : Site (SequenceAverages.N0 W.A)} (hx : x ∈ enl q.1 5) :
    PlaqBoundHS W.Φ.U {z | dist (W.sh.fine.ef z) (W.A.ef x) ≤ 20 * a0 W.A}
      (10 * cc * W.gain ^ 2) := by
  refine (hW.plaqBoundHS_near hcc hq (r := 0) hY hx).mono (fun z hz ↦ ?_) ?_
  · refine (Set.mem_ofPred.1 hz).trans ?_
    have h₃ := W.twelve_mul_sp_le_sM
    have h₄ := W.mul_a0_le_sp hL
    have h₅ := a0_pos W.A
    linarith
  · have h₀ := a0_pos W.sh.fine
    have h₁ := W.sh.a0_fine_le_a0
    have h₂ := SeqDom.sp_pos (k := W.A.k) W.A.Lpos W.n
    unfold gain
    gcongr

/-- The plaquettes of run B near `□` are at most a given `c`, if `c_□ ≤ c/10`. -/
theorem IsAdmissible.plaqBoundHS_near_centre_le {L RW RX m₀ e₀ mM : ℕ} {β cc cE γ c : ℝ}
    (hW : W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ) (hL : 28 ≤ W.A.L) (hcc₀ : 0 ≤ cc)
    (hcc : cc ≤ min (c / 10) (1 / (5120 * Real.sqrt N))) {q : DCube W.hD} {q' : DCube W.hD'}
    (hq : IsSameCube W.sh q.1 q'.1) (hY : enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y)
    {x : Site (SequenceAverages.N0 W.A)} (hx : x ∈ enl q.1 5) :
    PlaqBoundHS W.Φ.U {z | dist (W.sh.fine.ef z) (W.A.ef x) ≤ 6 * a0 W.A} c := by
  refine (hW.plaqBoundHS_near_centre hL hcc₀ (hcc.trans (min_le_right _ _)) hq hY hx).mono
    (fun _ h ↦ (Set.mem_ofPred.1 h).trans (by linarith [a0_pos W.A])) ?_
  have h₁ := hcc.trans (min_le_left _ _)
  have h₂ : W.gain ^ 2 ≤ 1 := pow_le_one₀ W.gain_pos.le W.gain_le_one
  nlinarith

end TwoRunWalkSetting

open TwoRunWalkSetting

/-- **The commutators `[Q₁, h²_□]` and `[Q'₁, h²_□]`** (Supplement, the proof of
`lem:two-run-one-cube`(b), (i)): for a form bounded by `M` on `□̃¹` they are at most `C (a₀/a_n) M`,
and they vanish outside `□̃⁰`.  The function `h²_□` is that of each run. -/
theorem exists_norm_commutator_h2D_le [NeZero N] (G : GaugeGroup N) (L RW RX : ℕ) (hL : 28 ≤ L) :
    ∃ c > 0, ∃ C > 0, ∀ {W : TwoRunWalkSetting N} {m₀ e₀ mM : ℕ} {β cc cE γ : ℝ},
      W.IsAdmissible G L RW RX m₀ e₀ mM β cc cE γ → 0 ≤ cc → cc ≤ c →
      ∀ {q : DCube W.hD} {q' : DCube W.hD'}, IsSameCube W.sh q.1 q'.1 →
      enl q'.1 9 ⊆ W.sh.fine.ef ⁻¹' W.Y →
      ∀ {w : Form1 N (SequenceAverages.N0 W.sh.fine)} {M : ℝ}, 0 ≤ M →
      (∀ z ∈ enl q'.1 1, ∀ μ, ‖w μ z‖ ≤ M) →
      ∀ μ x,
      (x ∉ enl q.1 0 →
        W.sh.fieldMap W.Φ.U (HL (h2D W.hD' q'.1) w) μ x -
            HL (h2D W.hD q.1) (W.sh.fieldMap W.Φ.U w) μ x = 0 ∧
          W.sh.scalarMap W.Φ.U (hmul (h2D W.hD' q'.1) (w μ)) x -
            hmul (h2D W.hD q.1) (W.sh.scalarMap W.Φ.U (w μ)) x = 0) ∧
      ‖W.sh.fieldMap W.Φ.U (HL (h2D W.hD' q'.1) w) μ x -
          HL (h2D W.hD q.1) (W.sh.fieldMap W.Φ.U w) μ x‖ ≤ C * (W.gain * M) ∧
      ‖W.sh.scalarMap W.Φ.U (hmul (h2D W.hD' q'.1) (w μ)) x -
          hmul (h2D W.hD q.1) (W.sh.scalarMap W.Φ.U (w μ)) x‖ ≤ C * (W.gain * M) := by
  obtain ⟨c, hc, C, hC, H⟩ := IsLocalShift.exists_norm_maps_commutator_le G L (by omega)
  obtain ⟨K, hK, hosc⟩ := exists_abs_h2D_sub_le L
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  refine ⟨min (c / 10) (1 / (5120 * Real.sqrt N)), by positivity, C * (K * 7), by positivity, ?_⟩
  intro W m₀ e₀ mM β cc cE γ hW hcc₀ hcc q q' hq hY w M hM hw μ x
  have hLA : 28 ≤ W.A.L := hL.trans_eq hW.L_eq.symm
  have ha := a0_pos W.A
  have hg := W.gain_pos
  by_cases hx : x ∈ enl q.1 0
  · refine ⟨fun h ↦ absurd hx h, ?_⟩
    have hP := hW.plaqBoundHS_near_centre_le hLA hcc₀ hcc hq hY (enl_mono q.1 (by norm_num) hx)
    have h := H W.sh hW.L_eq (τ := K * (7 * (a0 W.A / sM W.A W.n))) (φ := h2D W.hD' q'.1)
      hW.gauge hP (fun z hz ↦ hosc W hW.L_eq q' z _ (by rwa [W.sh.ef_fineBase]))
      (fun z hz μ ↦ hw z (mem_enl_fine_of_dist_le hLA hq hx (hz.trans (by linarith))) μ) μ
    rw [h2D_fineBase hq] at h
    have hle : C * (K * (7 * (a0 W.A / sM W.A W.n)) * M) ≤ C * (K * 7) * (W.gain * M) := by
      have := W.a0_div_sM_le_gain
      calc _ = C * (K * 7) * (a0 W.A / sM W.A W.n * M) := by ring
        _ ≤ _ := by gcongr
    exact ⟨h.2.1.trans hle, h.2.2.trans hle⟩
  · have hz (z) (hz : dist (W.sh.fine.ef z) (W.A.ef x) ≤ 5 * a0 W.A) : h2D W.hD' q'.1 z = 0 :=
      h2D_eq_zero_of_dist_le hLA hq hx (hz.trans (by linarith))
    have h₀ := h2D_eq_zero hLA hq hx
    have h₁ : W.sh.fieldMap W.Φ.U (HL (h2D W.hD' q'.1) w) μ x -
        HL (h2D W.hD q.1) (W.sh.fieldMap W.Φ.U w) μ x = 0 := by
      rw [W.sh.fieldMap_congr W.Φ.U (w' := 0) (fun z h ν ↦ by simp [HL_apply, hmul, hz z h]),
        map_zero]
      simp [HL_apply, hmul, h₀]
    have h₂ : W.sh.scalarMap W.Φ.U (hmul (h2D W.hD' q'.1) (w μ)) x -
        hmul (h2D W.hD q.1) (W.sh.scalarMap W.Φ.U (w μ)) x = 0 := by
      rw [W.sh.scalarMap_congr W.Φ.U (l' := 0) (fun z h ↦ by simp [hmul, hz z h]), map_zero]
      simp [hmul, h₀]
    rw [h₁, h₂, norm_zero]
    exact ⟨fun _ ↦ ⟨rfl, rfl⟩, by positivity, by positivity⟩

end CoreLean.WilsonLoop
