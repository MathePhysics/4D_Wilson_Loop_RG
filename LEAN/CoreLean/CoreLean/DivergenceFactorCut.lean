module

public import CoreLean.LocalUnitsAverages
public import CoreLean.SFAnalyticGp

@[expose] public section

/-! **The family `1_{Ω_D}h²_□D^*_𝐔`** (`lem:local-units`(ii), second factor, with the cut-off after the divergence). The
sum `Σ_□h²_□` equals one on `Ω_D`, and the functions `h_□` may be nonzero outside `Ω_D`; with the indicator of `Ω_D`
`Σ_□1_{Ω_D}h²_□D^*_𝐔A = 1_{Ω_D}D^*_𝐔A` for every form `A`, and `G'` and `P` depend on `D^*_𝐔A` at the sites of `Ω_D`
only. The bound uses that `h_□` vanishes outside a ball around the centre of `□`, so the block of `x - e_μ` lies in
`□̃⁴` for `h_□(x) ≠ 0` (`bc_near`).
* `h2c`, `near_of_hW`, `cutDs_le_of`, `cutDs_family`, `cutDs_sum`, `cutDsOp`, `exp_cutDs`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators

open Classical

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`1_{Ω_D}h²_□`.** -/
def h2c (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) (x : Site (SequenceAverages.N0 S)) : ℝ :=
  if S.ef x ∈ ΩD then h2D hD q x else 0

lemma h2c_zero (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} {x : Site (SequenceAverages.N0 S)}
    (h0 : hWDir S hM hR hD q x = 0) : h2c hD q x = 0 := by
  simp [h2c, h2D, h0]

lemma h2c_mem (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) (x : Site (SequenceAverages.N0 S)) :
    0 ≤ h2c hD q x ∧ h2c hD q x ≤ 1 := by
  have hh : 0 ≤ hWDir S hM hR hD q x ∧ hWDir S hM hR hD q x ≤ 1 :=
    (toDomainsDirichlet S hM hR hD).pu_mem q (WalkBridge.lift S x)
  unfold h2c h2D
  split_ifs
  · exact ⟨by positivity, pow_le_one₀ hh.1 hh.2⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- A site where `h_□` does not vanish and its backward neighbours lie within `s_j` of the centre of `□`. -/
lemma near_of_hW (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} {x : Site (SequenceAverages.N0 S)}
    (h0 : hWDir S hM hR hD q x ≠ 0) (μ : Fin 4) :
    dist (S.ef x) (cubeC hM hR (q := q)) < sM S q.1 ∧
      dist (S.ef (x - unit _ μ)) (cubeC hM hR (q := q)) < sM S q.1 := by
  have h1 := dist_lt_of_hW_ne hM hR (q := q) (dir_cutoff_ne_zero hM hR hD h0)
  have h12 := a0_le_sM (S := S) q.1 hM
  have hs := sM_pos (S := S) q.1
  have h2 := dist_ef_add_unit (x - unit _ μ) μ
  rw [sub_add_cancel, dist_comm] at h2
  have h3 := dist_triangle (S.ef (x - unit _ μ)) (S.ef x) (cubeC hM hR (q := q))
  constructor <;> linarith

/-- Sites within `s_j` of the centre lie in `□̃^m`. -/
lemma mem_enl_of_lt {q : Cube S hM hR} {x : Site (SequenceAverages.N0 S)}
    (hx : dist (S.ef x) (cubeC hM hR (q := q)) < sM S q.1) (m : ℕ) : x ∈ enl q m := by
  show dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((m : ℝ) + 1) * sM S q.1
  have hs := sM_pos (S := S) q.1
  have hm : (0 : ℝ) ≤ (m : ℝ) * sM S q.1 := by positivity
  linarith

/-- **The pointwise bound of `1_{Ω_D}h²_□D^*_{𝐔,μ}`**: `h²_□(x)‖D^*_{𝐔,μ}A_μ(x)‖ ≤ 2M` at the sites of `Δ(y)` if
`N_{y'}(A) ≤ M` at the points `y'` of `□̃⁴` with `d(y, y') ≤ 4L(L + 2)`. -/
lemma cutDs_le_of (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {G : GaugeGroup N} {c : ℝ} (hc : c ≤ 1 / 4) {Φ : Quad S N} (hΦ : Φ ∈ QSmall G c 9 q) (β : ℝ)
    (A : Form1 N (SequenceAverages.N0 S)) (y : WalkLocal.Bp S) {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1) (μ : Fin 4) {M : ℝ} (hM0 : 0 ≤ M)
    (hMn : ∀ y' : WalkLocal.Bp S, y'.1 ∈ enl q 4 → S.dF y.1 y'.1 ≤ 4 * S.L * (S.L + 2) →
      WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y' ≤ M) :
    ‖((h2c hD q x : ℝ) : ℂ) • Dbw (PairConcrete.aC S) Φ.U μ (A μ) x‖ ≤ 2 * M := by
  by_cases h0 : hWDir S hM hR hD q x = 0
  · rw [h2c_zero hD h0, Complex.ofReal_zero, zero_smul, norm_zero]
    positivity
  obtain ⟨hxc, hzc⟩ := near_of_hW hD h0 μ
  obtain ⟨hy4, hd⟩ := bc_near hD hq y hx μ hzc
  obtain ⟨y', hy'⟩ : ∃ y' : WalkLocal.Bp S,
      y' = ⟨SmallFieldBlocks.bc S.toDomSeq (x - unit _ μ), SFBounds.bc_mem_detB S _⟩ := ⟨_, rfl⟩
  have hMy : WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y' ≤ M := by rw [hy']; exact hMn _ hy4 hd
  have ha0 := SequenceAverages.a0_pos S
  have hz' : x - unit _ μ + unit _ μ ∈ enl q 9 := by rw [sub_add_cancel]; exact mem_enl_of_lt hxc 9
  have hAd := (qSmall_Ad_le hc hΦ (mem_enl_of_lt hzc 9) hz'
    (Dfw (PairConcrete.aC S) Φ.U μ (A μ) (x - unit _ μ))).2
  have hDf : ‖Dfw (PairConcrete.aC S) Φ.U μ (A μ) (x - unit _ μ)‖ ≤
      WalkLocal.retainedBlockNorm Φ.U β (.field 4) A y' := by
    have hb := blk_field_le Φ.U β (k := 4) A y' (x := x - unit _ μ) (by rw [hy']; exact SFBounds.mem_blk_bc S _)
    have hp : ‖Dfw (PairConcrete.aC S) Φ.U μ (A μ) (x - unit _ μ)‖ ≤ ‖fun j : Fin 4 × Fin 4 =>
        Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) Φ.U j.2 (A j.1) (x - unit _ μ)‖ :=
      norm_le_pi_norm (fun j : Fin 4 × Fin 4 => Dfw ((SequenceAverages.a0 S : ℝ) : ℂ) Φ.U j.2 (A j.1)
        (x - unit _ μ)) (μ, μ)
    have hv := mul_nonneg (inv_nonneg.2 (mul_pos ha0 (pow_pos (show (0 : ℝ) < S.L by exact_mod_cast S.Lpos)
      (S.toDomSeq.sc y'.1))).le) (norm_nonneg (fun i => A i (x - unit _ μ)))
    have e : WalkLocal.aB S y' = (S.L : ℝ) ^ S.toDomSeq.sc y'.1 := rfl
    rw [e] at hb
    linarith
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h2c_mem hD q x).1,
    Dbw_eq_neg_Ad_Dfw, norm_neg]
  calc h2c hD q x * ‖Ad (Φ.U μ (x - unit _ μ))⁻¹ (Dfw (PairConcrete.aC S) Φ.U μ (A μ) (x - unit _ μ))‖
      ≤ 1 * (2 * ‖Dfw (PairConcrete.aC S) Φ.U μ (A μ) (x - unit _ μ)‖) :=
        mul_le_mul (h2c_mem hD q x).2 hAd (norm_nonneg _) zero_le_one
    _ ≤ 2 * M := by linarith

/-- The value of `1_{Ω_D}h²_□D^*_𝐔A` at a site. -/
lemma cutDs_apply (hD : GridDirichlet S hM hR ΩD) (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) (x : Site (SequenceAverages.N0 S)) :
    (hmulL (h2c hD q) ∘ₗ Ds1L (PairConcrete.aC S) U) A x =
      ∑ μ, ((h2c hD q x : ℝ) : ℂ) • Dbw (PairConcrete.aC S) U μ (A μ) x := by
  show ((h2c hD q x : ℝ) : ℂ) • (∑ μ, Dbw (PairConcrete.aC S) U μ (A μ) x) = _
  rw [Finset.smul_sum]

/-- **The family `1_{Ω_D}h²_□D^*_𝐔`**: with the walks `(□)`, on `𝔔_u` with `c_cube ≤ 1/4`, a family of walk terms from fields to
sources with the constants `(8e^{δD₀}, 0, δ)` for every `δ ≥ 0`, `D₀ = 4L(L + 2)`. -/
theorem cutDs_family (hD : GridDirichlet S hM hR ΩD) (RW : ℕ) {G : GaugeGroup N} {ccube : ℝ} (hc : ccube ≤ 1 / 4)
    (β : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    IsWalkFamily G (fieldKind1 β) sourceKind (Qu (hM := hM) (hR := hR) G ccube)
      (Real.exp (δ * (4 * S.L * (S.L + 2))) * 8) 0 δ ω (fun _ => Real.exp (δ * (4 * S.L * (S.L + 2))) * 8)
      (fun q Φ => LinearMap.toContinuousLinearMap (hmulL (h2c hD q.1) ∘ₗ Ds1L (PairConcrete.aC S) Φ.U)) := by
  have hzero : ∀ (q : Cube S hM hR) (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S))
      (x : Site (SequenceAverages.N0 S)), hWDir S hM hR hD q x = 0 →
        (hmulL (h2c hD q) ∘ₗ Ds1L (PairConcrete.aC S) U) A x = 0 := fun q U A x h0 => by
    rw [cutDs_apply]
    exact Finset.sum_eq_zero fun μ _ => by rw [h2c_zero hD h0, Complex.ofReal_zero, zero_smul]
  refine oneCube_family_near (fieldKind1 β) sourceKind _ Subtype.val Subtype.val_injective ω hω _ (by norm_num) 0 hδ
    (fun U f y => field_nonneg U β _ y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ hΦ f y hy M hM => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v _ => ?_) (fun q Φ u _ _ _ f => ?_)
  · -- it reads `A` on `□̃⁴`
    funext x
    by_cases h0 : hWDir S hM hR hD q.1 x = 0
    · exact (hzero q.1 _ _ x h0).trans (hzero q.1 _ _ x h0).symm
    refine (cutDs_apply hD q.1 _ _ x).trans (Eq.trans ?_ (cutDs_apply hD q.1 _ _ x).symm)
    refine Finset.sum_congr rfl fun μ _ => ?_
    obtain ⟨hxc, hzc⟩ := near_of_hW hD h0 μ
    show _ • ((PairConcrete.aC S)⁻¹ • (Ad (Φ.U μ (x - unit _ μ))⁻¹ (f μ (x - unit _ μ)) - f μ x)) =
      _ • ((PairConcrete.aC S)⁻¹ • (Ad (Φ.U μ (x - unit _ μ))⁻¹
        (if x - unit _ μ ∈ enl q.1 4 then f μ (x - unit _ μ) else 0) - (if x ∈ enl q.1 4 then f μ x else 0)))
    rw [ite_eq_left (mem_enl_of_lt hzc 4), ite_eq_left (mem_enl_of_lt hxc 4)]
  · -- it vanishes at the points outside `□̃⁴`
    refine le_antisymm (supSet_le_of _ _ le_rfl fun x hx => ?_) (supSet_nonneg _ _)
    have hz := hzero q.1 Φ.U f x (hWDir_zero_blk_far hD q.2 y hy (Finset.mem_coe.1 hx) 0).1
    refine (pi_norm_le_iff_of_nonneg le_rfl).2 fun _ => ?_
    exact (congrArg norm hz).le.trans norm_zero.le
  · -- the bound
    have hQ : Φ ∈ QSmall G ccube 9 q.1 := by
      have h := hΦ q.1 0 q.2 (Nat.zero_le _) subset_rfl
      unfold Qu at h
      rw [ite_eq_left rfl] at h
      exact h
    have hy9 : y.1 ∈ enl q.1 9 := by
      have : y.1 ∈ enl q.1 4 := hy
      unfold enl tcube at this ⊢
      have hs := sM_pos (S := S) q.1.1
      simp only [Set.mem_ofPred_eq] at this ⊢
      push_cast at this ⊢
      linarith
    rw [zpow_zero, mul_one]
    have hM0 : 0 ≤ M := (field_nonneg Φ.U β f y).trans (hM y hy ((dist_single_self (hω q) hy9).trans (by positivity)))
    refine supSet_le_of _ _ (by positivity) fun x hx => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun _ => ?_
    refine (congrArg norm (cutDs_apply hD q.1 Φ.U f x)).le.trans ((norm_sum_le _ _).trans ?_)
    calc ∑ μ : Fin 4, ‖((h2c hD q.1 x : ℝ) : ℂ) • Dbw (PairConcrete.aC S) Φ.U μ (f μ) x‖ ≤ ∑ _μ : Fin 4, 2 * M :=
          Finset.sum_le_sum fun μ _ => cutDs_le_of hD q.2 hc hQ β f y (Finset.mem_coe.1 hx) μ hM0
            fun y' hy' hd => hM y' hy' ((dist_single_le (hω q) hy9 y'.1).trans hd)
      _ = 8 * M := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  · -- it depends on the configuration on `□̃⁹`
    refine ContinuousLinearMap.ext fun A => ?_
    funext x
    by_cases h0 : hWDir S hM hR hD q.1 x = 0
    · exact (hzero q.1 _ _ x h0).trans (hzero q.1 _ _ x h0).symm
    refine (cutDs_apply hD q.1 _ _ x).trans (Eq.trans ?_ (cutDs_apply hD q.1 _ _ x).symm)
    refine Finset.sum_congr rfl fun μ _ => ?_
    obtain ⟨hxc, hzc⟩ := near_of_hW hD h0 μ
    have hz' : x - unit _ μ + unit _ μ ∈ enl q.1 9 := by rw [sub_add_cancel]; exact mem_enl_of_lt hxc 9
    show _ • ((PairConcrete.aC S)⁻¹ • (Ad (Φ.U μ (x - unit _ μ))⁻¹ (A μ (x - unit _ μ)) - A μ x)) =
      _ • ((PairConcrete.aC S)⁻¹ • (Ad (Φ'.U μ (x - unit _ μ))⁻¹ (A μ (x - unit _ μ)) - A μ x))
    rw [(hEq.2.1 μ (x - unit _ μ) (mem_enl_of_lt hzc 9) hz').1]
  · -- holomorphy
    refine WalkLocal.triple_linear_family_analyticAt fun A => AnalyticAt.pi fun x => ?_
    refine AnalyticAt.congr ?_ (Filter.Eventually.of_forall fun v' => (cutDs_apply hD q.1 (Quad.move U v').U A x).symm)
    exact Finset.analyticAt_fun_sum _ fun μ _ => (SFBounds.Dbw_analyticAt_of_links (f := fun _ => A μ) _
      (fun ν z => move_val_analyticAt U v ν z) (fun _ => analyticAt_const) μ x).const_smul (c := ((h2c hD q.1 x : ℝ) : ℂ))
  · -- covariance
    funext x
    show ((h2c hD q.1 x : ℝ) : ℂ) • Ds1 (PairConcrete.aC S) (Φ.U.gauge u) (fun μ x => Ad (u x) (f μ x)) x =
      Ad (u x) (((h2c hD q.1 x : ℝ) : ℂ) • Ds1 (PairConcrete.aC S) Φ.U f x)
    rw [Ad_smul]
    exact congrArg (((h2c hD q.1 x : ℝ) : ℂ) • ·) (congrFun (Ds1_gauge (PairConcrete.aC S) Φ.U u f) x)

/-- **`Σ_□1_{Ω_D}h²_□D^*_𝐔A = 1_{Ω_D}D^*_𝐔A`** for every form `A`. -/
lemma cutDs_sum (hD : GridDirichlet S hM hR ΩD) (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
      (hmulL (h2c hD q.1) ∘ₗ Ds1L (PairConcrete.aC S) U) A =
        (S.ef ⁻¹' ΩD).indicator (Ds1L (PairConcrete.aC S) U A) := by
  funext x
  rw [Finset.sum_apply]
  show ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
    ((h2c hD q.1 x : ℝ) : ℂ) • Ds1L (PairConcrete.aC S) U A x = _
  rw [← Finset.sum_smul, ← Complex.ofReal_sum]
  by_cases hx : S.ef x ∈ ΩD
  · simp only [h2c, ite_eq_left hx, h2D]
    rw [hWDir_sum_D hD hx, Complex.ofReal_one, one_smul]
    exact (Set.indicator_of_mem (s := S.ef ⁻¹' ΩD) hx _).symm
  · simp only [h2c, ite_eq_right hx, Finset.sum_const_zero, Complex.ofReal_zero, zero_smul]
    exact (Set.indicator_of_notMem (s := S.ef ⁻¹' ΩD) hx _).symm

variable (N) in
/-- **The operator of the family `(1_{Ω_D}h²_□D^*_𝐔)_□`.** -/
def cutDsOp (hD : GridDirichlet S hM hR ΩD) (U : Config N (SequenceAverages.N0 S)) :
    Form1 N (SequenceAverages.N0 S) →L[ℂ] (Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ) :=
  ∑ q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q},
    LinearMap.toContinuousLinearMap (hmulL (h2c hD q.1) ∘ₗ Ds1L (PairConcrete.aC S) U)

/-- It is `1_{Ω_D}D^*_𝐔`. -/
lemma cutDsOp_apply (hD : GridDirichlet S hM hR ΩD) (U : Config N (SequenceAverages.N0 S))
    (A : Form1 N (SequenceAverages.N0 S)) :
    cutDsOp N hD U A = (S.ef ⁻¹' ΩD).indicator (Ds1L (PairConcrete.aC S) U A) := by
  rw [cutDsOp, _root_.sum_apply]
  exact cutDs_sum hD U A

lemma exp_cutDs (hD : GridDirichlet S hM hR ΩD) (Φ : Quad S N) :
    IsWalkExpansion (fun (q : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q}) Φ =>
      LinearMap.toContinuousLinearMap (hmulL (h2c hD q.1) ∘ₗ Ds1L (PairConcrete.aC S) Φ.U)) Φ
      (cutDsOp N hD Φ.U) := fun f => by
  rw [cutDsOp, _root_.sum_apply]
  exact hasSum_fintype _

end WalkFamilies
end CoreLean

end
