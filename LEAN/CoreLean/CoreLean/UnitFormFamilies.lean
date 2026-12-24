module

public import CoreLean.UnitFormSite
public import CoreLean.LocalUnitsDiam

@[expose] public section

/-! # `lem:unit-form-walks`, (UF4e): the three families of terms of one cube

BALABAN_CORE.tex, proof of `lem:unit-form-walks`, "Terms of one cube": the three operators satisfy `eq:one-cube` with the
number `b_loc`, `p = 0`, and the supremum over the points `y'` with `|y - y'|_∞ ≤ 2La_n`; by the second statement of
`lem:one-cube` each of the three collections is a family of walk terms with the constants `(e^{2L²δ₀}b_loc, 0, δ₀/4)`.

* `dF_near_le`: two sites of `□̃⁴` at the distance at most `Ka_j` are at the weighted distance at most `4KL` (the segment
  stays in `Ω_{j-1}`, `dF_enl4_le`); for the boxes `Δ'_c` (`K = 3L`) the bound is `12L²`, independent of `M_w`. -/

open Set
open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages Blocks

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **Two sites of `□̃⁴` at the distance at most `Ka_j` are at the weighted distance at most `4KL`**: the segment between
them stays within `15M_wa_j` of the centre, in `Ω_{j-1}` (`near_mem_prev16`), where the weight is at most `a_{j-1}^{-1}`
(`wdist_seg_le`); its `ℓ¹`-length is at most `4Ka_j = 4KLa_{j-1}`. -/
lemma dF_near_le {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {ΩD : Set (Tor (ellT S.L S.mT))}
    (hD : GridDirichlet S hM hR ΩD) {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hRL : 16 * S.L ≤ S.R) {y y' : Site (SequenceAverages.N0 S)} (hy : y ∈ enl q 4) (hy' : y' ∈ enl q 4)
    {K : ℝ} (hK : 0 ≤ K) (hyy : (dinf y y' : ℝ) * eta S.L S.k ≤ K * sp S.L S.k q.1) :
    S.dF y y' ≤ 4 * K * S.L := by
  have he := eta_pos (k := S.k) S.Lpos
  have hs := sM_pos (S := S) q.1
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hyc : dist (S.ef y) (cubeC hM hR (q := q)) ≤ 5 * sM S q.1 := by
    have : dist (S.ef y) (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy
    push_cast at this; linarith
  have hy'c : dist (S.ef y') (cubeC hM hR (q := q)) ≤ 5 * sM S q.1 := by
    have : dist (S.ef y') (cubeC hM hR (q := q)) ≤ (((4 : ℕ) : ℝ) + 1) * sM S q.1 := hy'
    push_cast at this; linarith
  have hyy10 : (dinf y y' : ℝ) * eta S.L S.k ≤ 10 * sM S q.1 := by
    rw [← dist_ef_le_dinf]
    linarith [dist_triangle_right (S.ef y) (S.ef y') (cubeC hM hR (q := q))]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1,
      projT (ellT S.L S.mT) (S.lift y + t • S.dlift y y') ∈ (S.toContSeq).D.Ω ((q.1 : ℕ) - 1) := by
    intro t ht
    rw [D_Ω]
    rcases Nat.eq_zero_or_pos (q.1 : ℕ) with h0 | h1
    · rw [h0, Nat.zero_sub, S.Ω_zero]; trivial
    · refine near_mem_prev16 hRL (isWalkCube_of_InD hM hR (inD_of_inDdir S hM hR hD hq)) h1 ?_
      have h1 := S.dist_seg_le y y' ht
      have h2 := dist_triangle (projT (ellT S.L S.mT) (S.lift y + t • S.dlift y y')) (S.ef y)
        (cubeC hM hR (q := q))
      show dist (projT (ellT S.L S.mT) (S.lift y + t • S.dlift y y')) (cubeC hM hR (q := q)) ≤ 15 * sM S q.1
      linarith
  have h := wdist_seg_le (S.toContSeq).D (S.lift y) (S.dlift y y') ((q.1 : ℕ) - 1) hmem
  rw [projT_lift, projT_lift_dlift, sum_abs_dlift, D_a] at h
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos ((q.1 : ℕ) - 1)
  have hdF : S.dF y y' ≤ (sp S.L S.k ((q.1 : ℕ) - 1))⁻¹ * (d1 y y' * eta S.L S.k) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) h
  have hd1 : (d1 y y' : ℝ) ≤ 4 * dinf y y' := by exact_mod_cast d1_le_four_dinf S y y'
  have hpow : sp S.L S.k q.1 ≤ S.L * sp S.L S.k ((q.1 : ℕ) - 1) := by
    rcases Nat.eq_zero_or_pos (q.1 : ℕ) with h0 | h1
    · rw [h0]; simp only [Nat.zero_sub]; nlinarith [Lattices.sp_pos (k := S.k) S.Lpos 0]
    · have e : sp S.L S.k q.1 = S.L * sp S.L S.k ((q.1 : ℕ) - 1) := by
        calc sp S.L S.k q.1 = sp S.L S.k ((q.1 : ℕ) - 1 + 1) := by rw [Nat.sub_add_cancel h1]
          _ = S.L * sp S.L S.k ((q.1 : ℕ) - 1) := by simp only [sp, pow_succ]; ring
      exact e.le
  have hdeta : (d1 y y' : ℝ) * eta S.L S.k ≤ 4 * K * S.L * sp S.L S.k ((q.1 : ℕ) - 1) := by
    calc (d1 y y' : ℝ) * eta S.L S.k ≤ 4 * ((dinf y y' : ℝ) * eta S.L S.k) := by nlinarith
      _ ≤ 4 * (K * sp S.L S.k q.1) := by linarith
      _ ≤ 4 * (K * (S.L * sp S.L S.k ((q.1 : ℕ) - 1))) := by
          have := mul_le_mul_of_nonneg_left hpow hK; linarith
      _ = _ := by ring
  calc S.dF y y' ≤ (sp S.L S.k ((q.1 : ℕ) - 1))⁻¹ * (d1 y y' * eta S.L S.k) := hdF
    _ ≤ (sp S.L S.k ((q.1 : ℕ) - 1))⁻¹ * (4 * K * S.L * sp S.L S.k ((q.1 : ℕ) - 1)) :=
        mul_le_mul_of_nonneg_left hdeta (inv_nonneg.2 hspj.le)
    _ = 4 * K * S.L := by field_simp

open scoped Classical in
/-- `h̄_□² ≤ 1` on the torus (`Σ_□h_□² = 1`). -/
lemma hsq_le_one {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
    (hD : GridDirichlet T hM hR (Set.univ : Set (Tor (ellT T.L T.mT)))) {q : Cube T hM hR}
    (hq : (toDomainsDirichlet T hM hR hD).InD q) (c : LBond T) : hsq hD q c ≤ 1 := by
  have h1 := hWDir_sum_D hD (x := cm c) (Set.mem_univ _)
  calc hsq hD q c = hWDir T hM hR hD (⟨q, hq⟩ : {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q}).1
        (cm c) ^ 2 := rfl
    _ ≤ ∑ q' : {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q}, hWDir T hM hR hD q'.1 (cm c) ^ 2 :=
        Finset.single_le_sum (f := fun q' : {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q} =>
          hWDir T hM hR hD q'.1 (cm c) ^ 2) (fun q' _ => sq_nonneg _)
          (Finset.mem_univ (⟨q, hq⟩ : {q : Cube T hM hR // (toDomainsDirichlet T hM hR hD).InD q}))
    _ = 1 := h1

/-- `𝔔_small(c)` grows with `c`. -/
lemma qsmall_mono {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {G : GaugeGroup N} {c c' : ℝ}
    (hcc : c ≤ c') (m : ℕ) (q : Cube T hM hR) : QSmall (N := N) G c m q ⊆ QSmall G c' m q :=
  fun _ ⟨α, α₁, hα, hα₁, hlt, hs⟩ => ⟨α, α₁, hα, hα₁, hlt.trans_le hcc, hs⟩

/-- **The torus diameter of the box `⋃_{z ∈ Δ'_y}Bⁿ(z)`** is at most `(6h + 3)a_n = 3La_n`. -/
lemma box_dist_le (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) {y z₁ z₂ : Site (nn (hS S) S.mT S.k n)}
    (hz₁ : z₁ ∈ DeltaP y (hS S)) (hz₂ : z₂ ∈ DeltaP y (hS S)) {x w : Site (SequenceAverages.N0 S)}
    (hx : x ∈ blockN S n z₁) (hw : w ∈ blockN S n z₂) :
    dist (S.ef x) (S.ef w) ≤ 3 * S.L * sp S.L S.k n := by
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hz12 : Blocks.dinf z₂ z₁ ≤ 6 * hS S + 2 := by
    have h1 : Blocks.dinf z₂ y ≤ 3 * hS S + 1 := hz₂
    have h2 : Blocks.dinf z₁ y ≤ 3 * hS S + 1 := hz₁
    have := Blocks.dinf_triangle z₂ y z₁
    rw [Blocks.dinf_comm y z₁] at this
    omega
  have hlp : dist (levelPoint S n z₂) (levelPoint S n z₁) ≤ ((6 * hS S + 2 : ℕ) : ℝ) * sp S.L S.k n := by
    rw [dist_levelPoint S hn]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hz12) hspn.le
  push_cast at hlp
  have hw' : dist (S.ef w) (levelPoint S n z₂) ≤ sp S.L S.k n / 2 := hw
  have hx' : dist (S.ef x) (levelPoint S n z₁) ≤ sp S.L S.k n / 2 := hx
  have hLh : (S.L : ℝ) = 2 * hS S + 1 := by exact_mod_cast L_eq S
  have a1 := dist_triangle (S.ef x) (levelPoint S n z₁) (S.ef w)
  have a2 := dist_triangle (levelPoint S n z₁) (levelPoint S n z₂) (S.ef w)
  rw [dist_comm (levelPoint S n z₁) (levelPoint S n z₂)] at a2
  rw [dist_comm (S.ef w) (levelPoint S n z₂)] at hw'
  rw [hLh]
  nlinarith

/-- **The walk distance inside one box `Δ'_y` in `□̃⁴`, `□` of the index `n`,** is at most `12L²`
(`dist_single_le`, `dF_near_le` with `K = 3L`, `box_dist_le`, `dinf_eta_eq_dist`). -/
lemma walk_dist_box_le (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
      (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
    (hRL : 16 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q) (hqn : (q.1 : ℕ) = n)
    {RW : ℕ} {ω : RWalk hD RW} (hω : ω.cubes = [(q, 0)]) {y : Site (nn (hS S) S.mT S.k n)}
    (hbox : (⋃ z ∈ DeltaP y (hS S), blockN S n z) ⊆ enl (S := walkSeq S n mw hmw hC) q 4)
    {x x' : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
    (hx : x ∈ ⋃ z ∈ DeltaP y (hS S), blockN S n z) (hx' : x' ∈ ⋃ z ∈ DeltaP y (hS S), blockN S n z) :
    ω.dist x x' ≤ 12 * (S.L : ℝ) ^ 2 := by
  have hx4 := hbox hx
  have hx'4 := hbox hx'
  have hx9 : x ∈ enl (S := walkSeq S n mw hmw hC) q 9 := CoreLean.WalkFamilies.enl_mono q (show 4 ≤ 9 by norm_num) hx4
  obtain ⟨z₁, hz₁, hxz⟩ := Set.mem_iUnion₂.1 hx
  obtain ⟨z₂, hz₂, hxz'⟩ := Set.mem_iUnion₂.1 hx'
  have hd := box_dist_le S hn.le hz₁ hz₂ hxz hxz'
  have hL0 : (0 : ℝ) ≤ S.L := Nat.cast_nonneg _
  have hyy : (Blocks.dinf x x' : ℝ) * eta (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).k ≤
      (3 * S.L) * sp (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).k q.1 := by
    rw [dinf_eta_eq_dist hM hR x x', hqn]
    exact hd
  have h1 := dF_near_le hD hq hRL hx4 hx'4 (by positivity) hyy
  have h2 : (walkSeq S n mw hmw hC).dF x x' ≤ 4 * (3 * S.L) * S.L := h1
  calc ω.dist x x' ≤ (walkSeq S n mw hmw hC).dF x x' := dist_single_le hω hx9 x'
    _ ≤ 4 * (3 * S.L) * S.L := h2
    _ = 12 * (S.L : ℝ) ^ 2 := by ring

open scoped Classical in
/-- **The bound `eq:one-cube` of `𝒞^U_□ = h̄_□²Ĉ`** with the supremum over the points within the walk distance `12L²`:
at a bond `c` with `h̄_□(c) ≠ 0` from `𝖻(𝒪)`, `□` has the index `n`, `Ĉν(c) = (C_Vν)(b)` (`CmapV_bond_le`), the input
is read at `c` and at the bonds of the box of the (at most one) coarse bond carrying `b`, all in one box in `□̃⁴`, at the
walk distance at most `12L²` from `c₋` (`walk_dist_box_le`); `h̄_□² ≤ 1`. -/
lemma termCU_blk_le [NeZero N] (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
      (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hR2 : 2 * S.L ≤ (walkSeq S n mw hmw hC).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (hR3 : 3 ≤ S.R) (hRL : 16 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
    (hRM1 : (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R *
      (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    {RW : ℕ} {ω : RWalk hD RW} (hω : ω.cubes = [(q, 0)]) (V : Config N (nn (hS S) S.mT S.k n)) {Cb : ℝ}
    (hCb : 0 ≤ Cb)
    (hUBV : (q.1 : ℕ) = n → ∀ (y' : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4),
      (⋃ z ∈ DeltaP y' (hS S), blockN S n z) ⊆ enl (S := walkSeq S n mw hmw hC) q 9 →
      ‖Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) • RetainedUnit.qc V y' μ (hS S))‖ ≤ 2 * Lr (hS S) ^ 3 ∧
      (∀ B' : Form1 N (nn (hS S) S.mT S.k n),
        ‖((2 * hS S + 1 : ℕ) : ℂ) • RetainedUnit.Qt V y' μ (hS S) B'‖ ≤ Cb * normC y' (hS S) μ B'))
    (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (f : LBond (oldSeq S n) → Mat)
    (y : WalkLocal.Bp (walkSeq S n mw hmw hC)) (hy : y.1 ∈ enl (S := walkSeq S n mw hmw hC) q 4) {M : ℝ}
    (hMb : ∀ y' : WalkLocal.Bp (walkSeq S n mw hmw hC), y'.1 ∈ enl (S := walkSeq S n mw hmw hC) q 4 →
      ω.dist y.1 y'.1 ≤ 12 * (S.L : ℝ) ^ 2 → (dataKind (walkSeq S n mw hmw hC)).blk U f y' ≤ M) :
    (dataKind (walkSeq S n mw hmw hC)).blk U ((hMul (hsq hD q)).comp (chat S n V) f) y ≤
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * M := by
  have hy9 : y.1 ∈ enl (S := walkSeq S n mw hmw hC) q 9 := CoreLean.WalkFamilies.enl_mono q (show 4 ≤ 9 by norm_num) hy
  have hM0 : 0 ≤ M := (dataKind_blk_nonneg _ U f y).trans
    (hMb y hy ((dist_single_self hω hy9).trans (by positivity)))
  have hK0 : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb := by have := Lr_pos (hS S); positivity
  have hfle : ∀ (c' : LBond (oldSeq S n)) (y' : WalkLocal.Bp (walkSeq S n mw hmw hC)),
      layerInitialCenter c' = y' → y'.1 ∈ enl (S := walkSeq S n mw hmw hC) q 4 →
      ω.dist y.1 y'.1 ≤ 12 * (S.L : ℝ) ^ 2 → ‖f c'‖ ≤ M := fun c' y' hc' h4 hd =>
    (le_csSup (dataKind_blk_bdd _ f y') ⟨c', hc', rfl⟩).trans (hMb y' h4 hd)
  refine dataKind_blk_le _ U _ y (fun c hcy => ?_) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c' : LBond (oldSeq S n), c' = c := ⟨c, rfl⟩
  show ‖((hsq hD q c : ℝ) : ℂ) • chat S n V f c‖ ≤ (1 + 2 * Lr (hS S) ^ 3 * Cb) * M
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hW : hWDir _ hM hR hD q (cm c) = 0
  · have h0 : hsq hD q c = 0 := by
      show hWDir _ hM hR hD q (cm c) ^ 2 = 0
      rw [hW]; norm_num
    rw [h0, zero_mul]
    positivity
  have hW' : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c) ≠ 0 := hW
  have hle : ‖chat S n V f c‖ ≤ (1 + 2 * Lr (hS S) ^ 3 * Cb) * M := by
    rw [chat_apply]
    by_cases hcB : FromBO S n c
    · rw [liftFL_of hcB]
      have hqn := index_eq_of_hW S hn mw hmw hC hD hR3 q hq c hcB hW'
      have hyc : y.1 = LayerBump.initialFine (oldSeq S n) c := by
        rw [← hcy]; exact layerInitialCenter_val _ hRM1 c
      have hd0 : ω.dist y.1 y.1 ≤ 12 * (S.L : ℝ) ^ 2 := (dist_single_self hω hy9).trans (by positivity)
      refine CmapV_bond_le hn V hcB.choose (formOfDataL S n (bO S n) f) hM0 hCb ?_ ?_
      · have e := formOfDataL_of_mem hn subset_rfl f hcB.choose_spec.1
        rw [e, lbOf_eq hcB.choose_spec.2]
        exact hfle c y hcy hy hd0
      · intro c' _ hcb
        have hbox := box_of_hW S hn mw hmw hC hD hlev hR2 hRM hML q hq c hW' hcB c' hcb
        obtain ⟨hinv, hQ⟩ := hUBV hqn _ c'.1 (hbox.trans (CoreLean.WalkFamilies.enl_mono q (show 4 ≤ 9 by norm_num)))
        refine ⟨hinv, hQ, fun ν z hz => ?_⟩
        by_cases hbz : (ν, z) ∈ bO S n
        · have e := formOfDataL_of_mem hn subset_rfl f (b := (ν, z)) hbz
          dsimp only at e
          rw [e]
          set c'' := lbOf hn (ν, z) hbz
          have hm'' : LayerBump.initialFine (oldSeq S n) c'' ∈
              ⋃ w ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S), blockN S n w :=
            Set.mem_biUnion (inBc_deltaP hz.1) (cm_lbOf_mem hn hbz)
          have hmc : LayerBump.initialFine (oldSeq S n) c ∈
              ⋃ w ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S), blockN S n w := by
            have hz0 : hcB.choose.2 ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) := by
              rw [← hcb]
              exact inBc_deltaP (bondBc_bZero (by have := hlev n; omega)
                (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1).1
            have hx := cm_lbOf_mem hn hcB.choose_spec.1
            rw [lbOf_eq hcB.choose_spec.2] at hx
            exact Set.mem_biUnion hz0 hx
          have hdist := walk_dist_box_le S hn mw hmw hC hD hRL q hq hqn hω hbox hmc hm''
          have hv'' : (layerInitialCenter c'').1 = LayerBump.initialFine (oldSeq S n) c'' :=
            layerInitialCenter_val _ hRM1 c''
          refine hfle c'' (layerInitialCenter c'') rfl ?_ ?_
          · exact (congrArg (· ∈ enl (S := walkSeq S n mw hmw hC) q 4) hv'').mpr (hbox hm'')
          · exact (congrArg₂ ω.dist hyc hv'').trans_le hdist
        · rw [formOfDataL_of_not f hbz]
          simpa using hM0
    · rw [liftFL_of_not hcB, norm_zero]
      positivity
  calc hsq hD q c * ‖chat S n V f c‖ ≤ 1 * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * M) :=
        mul_le_mul (hsq_le_one hD hq c) hle (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

open scoped Classical in
/-- **The family `𝒞^U_□ = h̄_□²Ĉ`** (`lem:unit-form-walks`, terms of one cube): with the walks `(□)`, on every family of
local domains `𝔔` with `𝔔(□, 0)` small on `□̃⁹` with `α + α₁ < c`, a family of walk terms from data to data with the
constants `(e^{12L²δ}(1 + 2L³C_b), 0, δ)` (`oneCube_family_near`: reads `termCU_reads`, vanishing `hsq_blk_zero`,
bound `termCU_blk_le` with `unit_bounds_small`, locality `termCU_local`, holomorphy `termCU_holo`, covariance
`termCU_cov`). The numbers `c`, `C_b` depend on `G` and `h`. -/
theorem termCU_family [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h)
    (h28 : 28 ≤ 2 * h + 1) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 3 ≤ S.R →
      16 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R →
      (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (ω : {q : Cube (walkSeq S n mw hmw hC) hM hR // (toDomainsDirichlet _ hM hR hD).InD q} → RWalk hD RW),
      (∀ q, (ω q).cubes = [(q.1, 0)]) → ∀ {δ : ℝ}, 0 ≤ δ →
      IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔
        (Real.exp (δ * (12 * (S.L : ℝ) ^ 2)) * (1 + 2 * Lr h ^ 3 * Cb)) 0 δ ω
        (fun _ => Real.exp (δ * (12 * (S.L : ℝ) ^ 2)) * (1 + 2 * Lr h ^ 3 * Cb))
        (fun q Φ => (hMul (hsq hD q.1)).comp (chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))) := by
  obtain ⟨c₁, hc₁, hHolo⟩ := termCU_holo G hGc hN h hh
  obtain ⟨c₂, Cb, hc₂, hCb, hUB⟩ := unit_bounds_small G hGc hN h hh h28
  refine ⟨min c₁ c₂, Cb, lt_min hc₁ hc₂, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR hD hlev hR2 hRM hML hR3 hRL hRM1 RW 𝔔 h𝔔 ω hω δ hδ
  subst hSh
  have hb0 : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb := by have := Lr_pos (hS S); positivity
  have hQs : ∀ (q : {q : Cube (walkSeq S n mw hmw hC) hM hR // (toDomainsDirichlet _ hM hR hD).InD q})
      (Φ : Quad (walkSeq S n mw hmw hC) N), Admissible hD RW 𝔔 (enl q.1 9) Φ →
      Φ ∈ QSmall G (min c₁ c₂) 9 q.1 := fun q Φ hΦ => h𝔔 q.1 (hΦ q.1 0 q.2 (Nat.zero_le _) subset_rfl)
  refine oneCube_family_near (dataKind _) (dataKind _) 𝔔 Subtype.val Subtype.val_injective ω hω _ hb0 0
    (D₀ := 12 * (S.L : ℝ) ^ 2) hδ (fun U f y => dataKind_blk_nonneg _ U f y)
    (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_) (fun q Φ hΦ f y hy M hMb => ?_) (fun q Φ Φ' hEq => ?_)
    (fun q U v hΦ => ?_) (fun q Φ u _ _ _ f => ?_)
  · -- reads on `□̃⁴`
    funext (c : LBond (oldSeq S n))
    show ((hsq hD q.1 c : ℝ) : ℂ) • chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) f c =
      ((hsq hD q.1 c : ℝ) : ℂ) • chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)
        ((dataKind (walkSeq S n mw hmw hC)).rest (enl q.1 4) f) c
    by_cases hW : hWDir _ hM hR hD q.1 (cm c) = 0
    · have h0 : hsq hD q.1 c = 0 := by
        show hWDir _ hM hR hD q.1 (cm c) ^ 2 = 0
        rw [hW]; norm_num
      rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    · rw [termCU_reads S hn mw hmw hC hD hlev hR2 hRM hML q.1 q.2 _ c hW f]
      rfl
  · exact hsq_blk_zero hRM1 hD q.1 _ Φ.U f y hy
  · rw [zpow_zero, mul_one]
    obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW⟩ := hQs q Φ hΦ
    refine termCU_blk_le S hn mw hmw hC hD hlev hR2 hRM hML hR3 hRL hRM1 q.1 q.2 (hω q) _ hCb
      (fun hqn y' μ hbox => ?_) Φ.U f y hy hMb
    -- the unit maps at the small pair, where the index of `□` is `n`
    rw [hqn] at hSW
    obtain ⟨h1, h2, -⟩ := hUB (walkSeq S n mw hmw hC) rfl hlev (n := n) hn hα hα₁
      (hαc.trans_le (min_le_right _ _)) hSW Φ.U hUB0 y' μ hbox
    exact ⟨h1, h2⟩
  · refine ContinuousLinearMap.ext fun f => funext fun (c : LBond (oldSeq S n)) => ?_
    show ((hsq hD q.1 c : ℝ) : ℂ) • chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) f c =
      ((hsq hD q.1 c : ℝ) : ℂ) • chat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n) f c
    by_cases hW : hWDir _ hM hR hD q.1 (cm c) = 0
    · have h0 : hsq hD q.1 c = 0 := by
        show hWDir _ hM hR hD q.1 (cm c) ^ 2 = 0
        rw [hW]; norm_num
      rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    · rw [termCU_local S hn mw hmw hC hD hlev hR2 hRM hML q.1 q.2 Φ.U Φ'.U
        (fun κ x h1 h2 => (hEq.2.1 κ x h1 h2).1) c hW f]
  · exact hHolo S rfl hn mw hmw hC hD hlev hR2 hRM hML hR3 q.1 q.2 U v
      (qsmall_mono (min_le_left _ _) 9 q.1 (hQs q _ hΦ))
  · exact termCU_cov S hn mw hmw hC hD hlev q.1 Φ u f

open scoped Classical in
/-- **The support of `Ĉδ_cZ`**: a bond `c''` with `(Ĉδ_cZ)(c'') ≠ 0` is `c` or carries the central bond of a coarse
bond `c' ∈ 𝖼(𝒪)` whose box `B¹(c')` contains the bond of `c` (`CmapV_deltaB_zero`). -/
lemma chat_single_support [NeZero N] {S : SeqDom} {n : ℕ} (hn : n < S.k)
    (hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n) (V : Config N (nn (hS S) S.mT S.k n))
    (c c'' : LBond (oldSeq S n)) (Z : Mat) (h : chat S n V (Pi.single c Z) c'' ≠ 0) :
    ∃ hc : FromBO S n c, ∃ hc'' : FromBO S n c'', c'' = c ∨ ∃ c' ∈ cO S n,
      cb (hS S) S.mT S.k n c' = hc''.choose ∧
      BondBc (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) c'.1 hc.choose.1 hc.choose.2 := by
  rw [chat_apply] at h
  by_cases hc'' : FromBO S n c''
  · rw [liftFL_of hc''] at h
    by_cases hc : FromBO S n c
    · refine ⟨hc, hc'', ?_⟩
      have hbO := hc.choose_spec.1
      have hcl : lbOf hn hc.choose hbO = c := lbOf_eq hc.choose_spec.2
      have e2 : (Pi.single c Z : LBond (oldSeq S n) → Mat) = Pi.single (lbOf hn hc.choose hbO) Z := by
        rw [hcl]
      rw [e2, formOfDataL_single hn hbO] at h
      by_cases heq : hc''.choose = hc.choose
      · left
        have e := hc''.choose_spec.2
        rw [heq] at e
        exact Subtype.ext (e.symm.trans hc.choose_spec.2)
      · right
        by_contra hnot
        push_neg at hnot
        exact h (CmapV_deltaB_zero hroom V _ _ Z heq hnot)
    · exfalso
      apply h
      rw [formOfDataL_single_not hn hc]
      show CmapVL S n V 0 _ _ = 0
      rw [map_zero]
      rfl
  · exact absurd (liftFL_of_not hc'' _) h

open scoped Classical in
/-- **The bound `eq:one-cube` of `𝒞^T_□ = h̄_□²Ĉᵀ`**: `‖Ĉᵀν(c)‖ ≤ N(1 + 16L³C_b)M` (`chatT_site_le`), where `ν` is read at
the bonds `c''` with `(Ĉδ_cZ)(c'') ≠ 0` (`chat_single_support`), which lie with `c` in the box of one coarse bond, in
`□̃⁴`, at the walk distance at most `12L²` from `c₋` (`walk_dist_box_le`). -/
lemma termCT_blk_le [NeZero N] (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
      (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hR2 : 2 * S.L ≤ (walkSeq S n mw hmw hC).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (hR3 : 3 ≤ S.R) (hRL : 16 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
    (hRM1 : (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R *
      (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    {RW : ℕ} {ω : RWalk hD RW} (hω : ω.cubes = [(q, 0)]) (V : Config N (nn (hS S) S.mT S.k n)) {Cb : ℝ}
    (hCb : 0 ≤ Cb)
    (hUBV : (q.1 : ℕ) = n → ∀ (y' : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4),
      (⋃ z ∈ DeltaP y' (hS S), blockN S n z) ⊆ enl (S := walkSeq S n mw hmw hC) q 9 →
      ‖Ring.inverse (((2 * hS S + 1 : ℕ) : ℂ) • RetainedUnit.qc V y' μ (hS S))‖ ≤ 2 * Lr (hS S) ^ 3 ∧
      (∀ B' : Form1 N (nn (hS S) S.mT S.k n),
        ‖((2 * hS S + 1 : ℕ) : ℂ) • RetainedUnit.Qt V y' μ (hS S) B'‖ ≤ Cb * normC y' (hS S) μ B'))
    (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (f : LBond (oldSeq S n) → Mat)
    (y : WalkLocal.Bp (walkSeq S n mw hmw hC)) (hy : y.1 ∈ enl (S := walkSeq S n mw hmw hC) q 4) {M : ℝ}
    (hMb : ∀ y' : WalkLocal.Bp (walkSeq S n mw hmw hC), y'.1 ∈ enl (S := walkSeq S n mw hmw hC) q 4 →
      ω.dist y.1 y'.1 ≤ 12 * (S.L : ℝ) ^ 2 → (dataKind (walkSeq S n mw hmw hC)).blk U f y' ≤ M) :
    (dataKind (walkSeq S n mw hmw hC)).blk U ((hMul (hsq hD q)).comp (chatT S n V) f) y ≤
      N * ((1 + 16 * Lr (hS S) ^ 3 * Cb) * M) := by
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have hy9 : y.1 ∈ enl (S := walkSeq S n mw hmw hC) q 9 := CoreLean.WalkFamilies.enl_mono q (show 4 ≤ 9 by norm_num) hy
  have hM0 : 0 ≤ M := (dataKind_blk_nonneg _ U f y).trans
    (hMb y hy ((dist_single_self hω hy9).trans (by positivity)))
  have hK0 : 0 ≤ (N : ℝ) * ((1 + 16 * Lr (hS S) ^ 3 * Cb) * M) := by have := Lr_pos (hS S); positivity
  have hfle : ∀ (c' : LBond (oldSeq S n)) (y' : WalkLocal.Bp (walkSeq S n mw hmw hC)),
      layerInitialCenter c' = y' → y'.1 ∈ enl (S := walkSeq S n mw hmw hC) q 4 →
      ω.dist y.1 y'.1 ≤ 12 * (S.L : ℝ) ^ 2 → ‖f c'‖ ≤ M := fun c' y' hc' h4 hd =>
    (le_csSup (dataKind_blk_bdd _ f y') ⟨c', hc', rfl⟩).trans (hMb y' h4 hd)
  refine dataKind_blk_le _ U _ y (fun c hcy => ?_) hK0
  obtain ⟨c, rfl⟩ : ∃ c' : LBond (oldSeq S n), c' = c := ⟨c, rfl⟩
  show ‖((hsq hD q c : ℝ) : ℂ) • chatT S n V f c‖ ≤ N * ((1 + 16 * Lr (hS S) ^ 3 * Cb) * M)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hW : hWDir _ hM hR hD q (cm c) = 0
  · have h0 : hsq hD q c = 0 := by
      show hWDir _ hM hR hD q (cm c) ^ 2 = 0
      rw [hW]; norm_num
    rw [h0, zero_mul]
    exact hK0
  have hW' : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c) ≠ 0 := hW
  have hyc : y.1 = LayerBump.initialFine (oldSeq S n) c := by
    rw [← hcy]; exact layerInitialCenter_val _ hRM1 c
  have hd0 : ω.dist y.1 y.1 ≤ 12 * (S.L : ℝ) ^ 2 := (dist_single_self hω hy9).trans (by positivity)
  have hle : ‖chatT S n V f c‖ ≤ N * ((1 + 16 * Lr (hS S) ^ 3 * Cb) * M) := by
    refine chatT_site_le hn hroom V c f hCb hM0 (fun hc c' _ hin => ?_) (fun c'' ⟨Z, hZ⟩ => ?_)
    · have hqn := index_eq_of_hW S hn mw hmw hC hD hR3 q hq c hc hW'
      have hbox := box_of_hW_at S hn mw hmw hC hD hR2 hRM hML q hq c hW' hc
        (RetainedUnit.cm (hS S) S.mT S.k n c') (inBc_deltaP hin.1)
      exact hUBV hqn _ c'.1 (hbox.trans (CoreLean.WalkFamilies.enl_mono q (show 4 ≤ 9 by norm_num)))
    · obtain ⟨hc1, hc''1, hcase⟩ := chat_single_support hn hroom V c c'' Z hZ
      rcases hcase with heq | ⟨c', _, hcb, hin⟩
      · rw [heq]
        exact hfle c y hcy hy hd0
      · have hqn := index_eq_of_hW S hn mw hmw hC hD hR3 q hq c hc1 hW'
        have hbox := box_of_hW_at S hn mw hmw hC hD hR2 hRM hML q hq c hW' hc1
          (RetainedUnit.cm (hS S) S.mT S.k n c') (inBc_deltaP hin.1)
        have hm'' : LayerBump.initialFine (oldSeq S n) c'' ∈
            ⋃ w ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S), blockN S n w := by
          have hz0 : hc''1.choose.2 ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S) := by
            rw [← hcb]
            exact inBc_deltaP (bondBc_bZero hroom (RetainedUnit.cm (hS S) S.mT S.k n c') c'.1).1
          have hx := cm_lbOf_mem hn hc''1.choose_spec.1
          rw [lbOf_eq hc''1.choose_spec.2] at hx
          exact Set.mem_biUnion hz0 hx
        have hmc : LayerBump.initialFine (oldSeq S n) c ∈
            ⋃ w ∈ DeltaP (RetainedUnit.cm (hS S) S.mT S.k n c') (hS S), blockN S n w := by
          have hx := cm_lbOf_mem hn hc1.choose_spec.1
          rw [lbOf_eq hc1.choose_spec.2] at hx
          exact Set.mem_biUnion (inBc_deltaP hin.1) hx
        have hdist := walk_dist_box_le S hn mw hmw hC hD hRL q hq hqn hω hbox hmc hm''
        have hv'' : (layerInitialCenter c'').1 = LayerBump.initialFine (oldSeq S n) c'' :=
          layerInitialCenter_val _ hRM1 c''
        refine hfle c'' (layerInitialCenter c'') rfl ?_ ?_
        · exact (congrArg (· ∈ enl (S := walkSeq S n mw hmw hC) q 4) hv'').mpr (hbox hm'')
        · exact (congrArg₂ ω.dist hyc hv'').trans_le hdist
  calc hsq hD q c * ‖chatT S n V f c‖ ≤ 1 * (N * ((1 + 16 * Lr (hS S) ^ 3 * Cb) * M)) :=
        mul_le_mul (hsq_le_one hD hq c) hle (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

open scoped Classical in
/-- **The family `𝒞^T_□ = h̄_□²Ĉᵀ`**: as `termCU_family`, with the constants `(e^{12L²δ}N(1 + 16L³C_b), 0, δ)`
(reads `termCT_reads`, bound `termCT_blk_le`, locality `termCT_local`, holomorphy `termCT_holo`, covariance
`termCT_cov`). -/
theorem termCT_family [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h)
    (h28 : 28 ≤ 2 * h + 1) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 3 ≤ S.R →
      16 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R →
      (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (ω : {q : Cube (walkSeq S n mw hmw hC) hM hR // (toDomainsDirichlet _ hM hR hD).InD q} → RWalk hD RW),
      (∀ q, (ω q).cubes = [(q.1, 0)]) → ∀ {δ : ℝ}, 0 ≤ δ →
      IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔
        (Real.exp (δ * (12 * (S.L : ℝ) ^ 2)) * (N * (1 + 16 * Lr h ^ 3 * Cb))) 0 δ ω
        (fun _ => Real.exp (δ * (12 * (S.L : ℝ) ^ 2)) * (N * (1 + 16 * Lr h ^ 3 * Cb)))
        (fun q Φ => (hMul (hsq hD q.1)).comp (chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n))) := by
  obtain ⟨c₁, hc₁, hHolo⟩ := termCT_holo G hGc hN h hh
  obtain ⟨c₂, Cb, hc₂, hCb, hUB⟩ := unit_bounds_small G hGc hN h hh h28
  refine ⟨min c₁ c₂, Cb, lt_min hc₁ hc₂, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR hD hlev hR2 hRM hML hR3 hRL hRM1 RW 𝔔 h𝔔 ω hω δ hδ
  subst hSh
  have hb0 : 0 ≤ (N : ℝ) * (1 + 16 * Lr (hS S) ^ 3 * Cb) := by have := Lr_pos (hS S); positivity
  have hQs : ∀ (q : {q : Cube (walkSeq S n mw hmw hC) hM hR // (toDomainsDirichlet _ hM hR hD).InD q})
      (Φ : Quad (walkSeq S n mw hmw hC) N), Admissible hD RW 𝔔 (enl q.1 9) Φ →
      Φ ∈ QSmall G (min c₁ c₂) 9 q.1 := fun q Φ hΦ => h𝔔 q.1 (hΦ q.1 0 q.2 (Nat.zero_le _) subset_rfl)
  refine oneCube_family_near (dataKind _) (dataKind _) 𝔔 Subtype.val Subtype.val_injective ω hω _ hb0 0
    (D₀ := 12 * (S.L : ℝ) ^ 2) hδ (fun U f y => dataKind_blk_nonneg _ U f y)
    (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_) (fun q Φ hΦ f y hy M hMb => ?_) (fun q Φ Φ' hEq => ?_)
    (fun q U v hΦ => ?_) (fun q Φ u _ _ _ f => ?_)
  · funext (c : LBond (oldSeq S n))
    show ((hsq hD q.1 c : ℝ) : ℂ) • chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) f c =
      ((hsq hD q.1 c : ℝ) : ℂ) • chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)
        ((dataKind (walkSeq S n mw hmw hC)).rest (enl q.1 4) f) c
    by_cases hW : hWDir _ hM hR hD q.1 (cm c) = 0
    · have h0 : hsq hD q.1 c = 0 := by
        show hWDir _ hM hR hD q.1 (cm c) ^ 2 = 0
        rw [hW]; norm_num
      rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    · rw [termCT_reads S hn mw hmw hC hD hlev hR2 hRM hML q.1 q.2 _ c hW f]
      rfl
  · exact hsq_blk_zero hRM1 hD q.1 _ Φ.U f y hy
  · rw [zpow_zero, mul_one]
    obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW⟩ := hQs q Φ hΦ
    have := termCT_blk_le S hn mw hmw hC hD hlev hR2 hRM hML hR3 hRL hRM1 q.1 q.2 (hω q) _ hCb
      (fun hqn y' μ hbox => by
        rw [hqn] at hSW
        obtain ⟨h1, h2, -⟩ := hUB (walkSeq S n mw hmw hC) rfl hlev (n := n) hn hα hα₁
          (hαc.trans_le (min_le_right _ _)) hSW Φ.U hUB0 y' μ hbox
        exact ⟨h1, h2⟩) Φ.U f y hy hMb
    calc _ ≤ (N : ℝ) * ((1 + 16 * Lr (hS S) ^ 3 * Cb) * M) := this
      _ = _ := by ring
  · refine ContinuousLinearMap.ext fun f => funext fun (c : LBond (oldSeq S n)) => ?_
    show ((hsq hD q.1 c : ℝ) : ℂ) • chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) f c =
      ((hsq hD q.1 c : ℝ) : ℂ) • chatT S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n) f c
    by_cases hW : hWDir _ hM hR hD q.1 (cm c) = 0
    · have h0 : hsq hD q.1 c = 0 := by
        show hWDir _ hM hR hD q.1 (cm c) ^ 2 = 0
        rw [hW]; norm_num
      rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    · rw [termCT_local S hn mw hmw hC hD hlev hR2 hRM hML q.1 q.2 Φ.U Φ'.U
        (fun κ x h1 h2 => (hEq.2.1 κ x h1 h2).1) c hW f]
  · exact hHolo S rfl hn mw hmw hC hD hlev hR2 hRM hML hR3 q.1 q.2 U v
      (qsmall_mono (min_le_left _ _) 9 q.1 (hQs q _ hΦ))
  · exact termCT_cov S hn mw hmw hC hD hlev q.1 Φ u f

open scoped Classical in
/-- **The bound `eq:one-cube` of `𝒦^U_□ = h̄_□²(liftF𝒢R_{𝖻(𝒪)} - 1_{𝖻(𝒪)})`**: `‖(𝒢X)(b_c)‖ ≤ N·8|P_h|C_b²M`
(`g2op_site_le`), the data read on the boxes of the centres of the blocks containing the bond of `c`, in `□̃⁴`, at the
walk distance at most `12L²` from `c₋` (`walk_dist_box_le`); `‖1_{𝖻(𝒪)}ν(c)‖ ≤ ‖ν(c)‖`. -/
lemma termKU_blk_le [NeZero N] (S : SeqDom) {n : ℕ} (hn : n < S.k) (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM)
    (hC : RetainedBaseCells (oldSeq S n) mw) {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
      (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
    (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hR2 : 2 * S.L ≤ (walkSeq S n mw hmw hC).R)
    (hRM : 2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ 3 ≤ S.L ^ mw)
    (hR3 : 3 ≤ S.R) (hRL : 16 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R)
    (hRM1 : (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R *
      (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM)
    (q : Cube (walkSeq S n mw hmw hC) hM hR) (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    {RW : ℕ} {ω : RWalk hD RW} (hω : ω.cubes = [(q, 0)]) (V : Config N (nn (hS S) S.mT S.k n)) {Cb : ℝ}
    (hCb : 0 ≤ Cb)
    (hUBV : (q.1 : ℕ) = n → ∀ (y' : Site (nn (hS S) S.mT S.k n)) (μ : Fin 4),
      (⋃ z ∈ DeltaP y' (hS S), blockN S n z) ⊆ enl (S := walkSeq S n mw hmw hC) q 9 →
      ∀ (x : BlockPaths.Pts (hS S)) (B' : Form1 N (nn (hS S) S.mT S.k n)),
        ‖Btil V y' (hS S) x B'‖ ≤ Cb * normC y' (hS S) μ B')
    (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (f : LBond (oldSeq S n) → Mat)
    (y : WalkLocal.Bp (walkSeq S n mw hmw hC)) (hy : y.1 ∈ enl (S := walkSeq S n mw hmw hC) q 4) {M : ℝ}
    (hMb : ∀ y' : WalkLocal.Bp (walkSeq S n mw hmw hC), y'.1 ∈ enl (S := walkSeq S n mw hmw hC) q 4 →
      ω.dist y.1 y'.1 ≤ 12 * (S.L : ℝ) ^ 2 → (dataKind (walkSeq S n mw hmw hC)).blk U f y' ≤ M) :
    (dataKind (walkSeq S n mw hmw hC)).blk U
      ((hMul (hsq hD q)).comp (ghat S n V - restrS S n (bO S n)) f) y ≤
      (N * (8 * (Fintype.card (BlockPaths.Pts (hS S)) : ℝ) * Cb ^ 2) + 1) * M := by
  have hroom : 4 * hS S + 2 ≤ nn (hS S) S.mT S.k n := by have := hlev n; omega
  have hy9 : y.1 ∈ enl (S := walkSeq S n mw hmw hC) q 9 := CoreLean.WalkFamilies.enl_mono q (show 4 ≤ 9 by norm_num) hy
  have hM0 : 0 ≤ M := (dataKind_blk_nonneg _ U f y).trans
    (hMb y hy ((dist_single_self hω hy9).trans (by positivity)))
  have hK0 : 0 ≤ ((N : ℝ) * (8 * (Fintype.card (BlockPaths.Pts (hS S)) : ℝ) * Cb ^ 2) + 1) * M := by positivity
  have hfle : ∀ (c' : LBond (oldSeq S n)) (y' : WalkLocal.Bp (walkSeq S n mw hmw hC)),
      layerInitialCenter c' = y' → y'.1 ∈ enl (S := walkSeq S n mw hmw hC) q 4 →
      ω.dist y.1 y'.1 ≤ 12 * (S.L : ℝ) ^ 2 → ‖f c'‖ ≤ M := fun c' y' hc' h4 hd =>
    (le_csSup (dataKind_blk_bdd _ f y') ⟨c', hc', rfl⟩).trans (hMb y' h4 hd)
  refine dataKind_blk_le _ U _ y (fun c hcy => ?_) hK0
  obtain ⟨c, rfl⟩ : ∃ c' : LBond (oldSeq S n), c' = c := ⟨c, rfl⟩
  show ‖((hsq hD q c : ℝ) : ℂ) • (ghat S n V f c - restrS S n (bO S n) f c)‖ ≤
    ((N : ℝ) * (8 * (Fintype.card (BlockPaths.Pts (hS S)) : ℝ) * Cb ^ 2) + 1) * M
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  by_cases hW : hWDir _ hM hR hD q (cm c) = 0
  · have h0 : hsq hD q c = 0 := by
      show hWDir _ hM hR hD q (cm c) ^ 2 = 0
      rw [hW]; norm_num
    rw [h0, zero_mul]
    exact hK0
  have hW' : hWDir _ hM hR hD q (LayerBump.initialFine (oldSeq S n) c) ≠ 0 := hW
  have hyc : y.1 = LayerBump.initialFine (oldSeq S n) c := by
    rw [← hcy]; exact layerInitialCenter_val _ hRM1 c
  have hd0 : ω.dist y.1 y.1 ≤ 12 * (S.L : ℝ) ^ 2 := (dist_single_self hω hy9).trans (by positivity)
  have hfc : ‖f c‖ ≤ M := hfle c y hcy hy hd0
  have hres : ‖restrS S n (bO S n) f c‖ ≤ M := by
    rw [restrS_apply]
    split_ifs
    · exact hfc
    · simpa using hM0
  have hg : ‖ghat S n V f c‖ ≤ N * (8 * (Fintype.card (BlockPaths.Pts (hS S)) : ℝ) * Cb ^ 2 * M) := by
    rw [ghat_apply]
    by_cases hcB : FromBO S n c
    · rw [liftFL_of hcB]
      have hqn := index_eq_of_hW S hn mw hmw hC hD hR3 q hq c hcB hW'
      refine g2op_site_le hn hroom V hcB.choose (formOfDataL S n (bO S n) f) hCb hM0 fun y'' hin1 _ => ?_
      have hz0 : hcB.choose.2 ∈ DeltaP (up (hS S) S.mT S.k n y'') (hS S) :=
        inBc_deltaP (μ := 0) (Or.inl hin1)
      have hbox := box_of_hW_at S hn mw hmw hC hD hR2 hRM hML q hq c hW' hcB (up (hS S) S.mT S.k n y'') hz0
      refine ⟨hUBV hqn _ 0 (hbox.trans (CoreLean.WalkFamilies.enl_mono q (show 4 ≤ 9 by norm_num))), fun ν z hz => ?_⟩
      by_cases hbz : (ν, z) ∈ bO S n
      · have e := formOfDataL_of_mem hn subset_rfl f (b := (ν, z)) hbz
        dsimp only at e
        rw [e]
        set c'' := lbOf hn (ν, z) hbz
        have hm'' : LayerBump.initialFine (oldSeq S n) c'' ∈
            ⋃ w ∈ DeltaP (up (hS S) S.mT S.k n y'') (hS S), blockN S n w :=
          Set.mem_biUnion (inBc_deltaP hz.1) (cm_lbOf_mem hn hbz)
        have hmc : LayerBump.initialFine (oldSeq S n) c ∈
            ⋃ w ∈ DeltaP (up (hS S) S.mT S.k n y'') (hS S), blockN S n w := by
          have hx := cm_lbOf_mem hn hcB.choose_spec.1
          rw [lbOf_eq hcB.choose_spec.2] at hx
          exact Set.mem_biUnion hz0 hx
        have hdist := walk_dist_box_le S hn mw hmw hC hD hRL q hq hqn hω hbox hmc hm''
        have hv'' : (layerInitialCenter c'').1 = LayerBump.initialFine (oldSeq S n) c'' :=
          layerInitialCenter_val _ hRM1 c''
        refine hfle c'' (layerInitialCenter c'') rfl ?_ ?_
        · exact (congrArg (· ∈ enl (S := walkSeq S n mw hmw hC) q 4) hv'').mpr (hbox hm'')
        · exact (congrArg₂ ω.dist hyc hv'').trans_le hdist
      · rw [formOfDataL_of_not f hbz]
        simpa using hM0
    · rw [liftFL_of_not hcB, norm_zero]
      positivity
  have hle : ‖ghat S n V f c - restrS S n (bO S n) f c‖ ≤
      ((N : ℝ) * (8 * (Fintype.card (BlockPaths.Pts (hS S)) : ℝ) * Cb ^ 2) + 1) * M := by
    calc _ ≤ ‖ghat S n V f c‖ + ‖restrS S n (bO S n) f c‖ := norm_sub_le _ _
      _ ≤ N * (8 * (Fintype.card (BlockPaths.Pts (hS S)) : ℝ) * Cb ^ 2 * M) + M := add_le_add hg hres
      _ = _ := by ring
  calc hsq hD q c * ‖ghat S n V f c - restrS S n (bO S n) f c‖
      ≤ 1 * (((N : ℝ) * (8 * (Fintype.card (BlockPaths.Pts (hS S)) : ℝ) * Cb ^ 2) + 1) * M) :=
        mul_le_mul (hsq_le_one hD hq c) hle (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

open scoped Classical in
/-- **The family `𝒦^U_□ = h̄_□²(liftF𝒢R_{𝖻(𝒪)} - 1_{𝖻(𝒪)})`**: as `termCU_family`, with the constants
`(e^{12L²δ}(N·8|P_h|C_b² + 1), 0, δ)` (reads `termKU_reads`, bound `termKU_blk_le`, locality `termKU_local`,
holomorphy `termKU_holo`, covariance `termKU_cov` at the pairs `Φ`, `Φ^u` small on `□̃⁹`). -/
theorem termKU_family [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (hh : 1 ≤ h)
    (h28 : 28 ≤ 2 * h + 1) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))),
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 3 ≤ S.R →
      16 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R →
      (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ (ω : {q : Cube (walkSeq S n mw hmw hC) hM hR // (toDomainsDirichlet _ hM hR hD).InD q} → RWalk hD RW),
      (∀ q, (ω q).cubes = [(q.1, 0)]) → ∀ {δ : ℝ}, 0 ≤ δ →
      IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔
        (Real.exp (δ * (12 * (S.L : ℝ) ^ 2)) *
          (N * (8 * (Fintype.card (BlockPaths.Pts h) : ℝ) * Cb ^ 2) + 1)) 0 δ ω
        (fun _ => Real.exp (δ * (12 * (S.L : ℝ) ^ 2)) *
          (N * (8 * (Fintype.card (BlockPaths.Pts h) : ℝ) * Cb ^ 2) + 1))
        (fun q Φ => (hMul (hsq hD q.1)).comp
          (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) - restrS S n (bO S n))) := by
  obtain ⟨c₁, hc₁, hHolo⟩ := termKU_holo G hGc hN h hh
  obtain ⟨c₂, Cb, hc₂, hCb, hUB⟩ := unit_bounds_small G hGc hN h hh h28
  obtain ⟨c₃, hc₃, hCov⟩ := termKU_cov G hGc hN h hh
  refine ⟨min (min c₁ c₃) c₂, Cb, lt_min (lt_min hc₁ hc₃) hc₂, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR hD hlev hR2 hRM hML hR3 hRL hRM1 RW 𝔔 h𝔔 ω hω δ hδ
  subst hSh
  have hb0 : 0 ≤ (N : ℝ) * (8 * (Fintype.card (BlockPaths.Pts (hS S)) : ℝ) * Cb ^ 2) + 1 := by positivity
  have hQs : ∀ (q : {q : Cube (walkSeq S n mw hmw hC) hM hR // (toDomainsDirichlet _ hM hR hD).InD q})
      (Φ : Quad (walkSeq S n mw hmw hC) N), Admissible hD RW 𝔔 (enl q.1 9) Φ →
      Φ ∈ QSmall G (min (min c₁ c₃) c₂) 9 q.1 := fun q Φ hΦ =>
    h𝔔 q.1 (hΦ q.1 0 q.2 (Nat.zero_le _) subset_rfl)
  refine oneCube_family_near (dataKind _) (dataKind _) 𝔔 Subtype.val Subtype.val_injective ω hω _ hb0 0
    (D₀ := 12 * (S.L : ℝ) ^ 2) hδ (fun U f y => dataKind_blk_nonneg _ U f y)
    (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_) (fun q Φ hΦ f y hy M hMb => ?_) (fun q Φ Φ' hEq => ?_)
    (fun q U v hΦ => ?_) (fun q Φ u _ hΦ hΦ' f => ?_)
  · obtain ⟨f, rfl⟩ : ∃ f' : LBond (oldSeq S n) → Mat, f' = f := ⟨f, rfl⟩
    funext (c : LBond (oldSeq S n))
    show ((hsq hD q.1 c : ℝ) : ℂ) • (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) f c -
        restrS S n (bO S n) f c) =
      ((hsq hD q.1 c : ℝ) : ℂ) • (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n)
        ((dataKind (oldSeq S n)).rest (enl (S := walkSeq S n mw hmw hC) q.1 4) f) c -
        restrS S n (bO S n) ((dataKind (oldSeq S n)).rest (enl (S := walkSeq S n mw hmw hC) q.1 4) f) c)
    by_cases hW : hWDir _ hM hR hD q.1 (cm c) = 0
    · have h0 : hsq hD q.1 c = 0 := by
        show hWDir _ hM hR hD q.1 (cm c) ^ 2 = 0
        rw [hW]; norm_num
      rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    · have h4 : LayerBump.initialFine (oldSeq S n) c ∈ enl (S := walkSeq S n mw hmw hC) q.1 4 :=
        mem_enl4_of_hW hD hW
      have hr : restrS S n (bO S n) f c =
          restrS S n (bO S n) ((dataKind (oldSeq S n)).rest (enl (S := walkSeq S n mw hmw hC) q.1 4) f) c := by
        rw [restrS_apply, restrS_apply]
        split_ifs
        · exact (if_pos h4).symm
        · rfl
      rw [ghat_apply, ghat_apply, termKU_reads S hn mw hmw hC hD hlev hR2 hRM hML q.1 q.2 _ c hW f, hr]
  · exact hsq_blk_zero hRM1 hD q.1 _ Φ.U f y hy
  · rw [zpow_zero, mul_one]
    obtain ⟨α, α₁, hα, hα₁, hαc, U0, B, hUB0, hSW⟩ := hQs q Φ hΦ
    exact termKU_blk_le S hn mw hmw hC hD hlev hR2 hRM hML hR3 hRL hRM1 q.1 q.2 (hω q) _ hCb
      (fun hqn y' μ hbox => by
        rw [hqn] at hSW
        exact (hUB (walkSeq S n mw hmw hC) rfl hlev (n := n) hn hα hα₁
          (hαc.trans_le (min_le_right _ _)) hSW Φ.U hUB0 y' μ hbox).2.2) Φ.U f y hy hMb
  · refine ContinuousLinearMap.ext fun f => funext fun (c : LBond (oldSeq S n)) => ?_
    obtain ⟨f, rfl⟩ : ∃ f' : LBond (oldSeq S n) → Mat, f' = f := ⟨f, rfl⟩
    show ((hsq hD q.1 c : ℝ) : ℂ) • (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ.U n) f c -
        restrS S n (bO S n) f c) =
      ((hsq hD q.1 c : ℝ) : ℂ) • (ghat S n (RetainedUnit.Vq (hS S) S.mT S.k Φ'.U n) f c -
        restrS S n (bO S n) f c)
    by_cases hW : hWDir _ hM hR hD q.1 (cm c) = 0
    · have h0 : hsq hD q.1 c = 0 := by
        show hWDir _ hM hR hD q.1 (cm c) ^ 2 = 0
        rw [hW]; norm_num
      rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    · rw [ghat_apply, ghat_apply, termKU_local S hn mw hmw hC hD hlev hR2 hRM hML q.1 q.2 Φ.U Φ'.U
        (fun κ x h1 h2 => (hEq.2.1 κ x h1 h2).1) c hW]
  · exact hHolo S rfl hn mw hmw hC hD hlev hR2 hRM hML hR3 q.1 q.2 U v
      (qsmall_mono ((min_le_left _ _).trans (min_le_left _ _)) 9 q.1 (hQs q _ hΦ))
  · exact hCov S rfl hn mw hmw hC hD hlev hR2 hRM hML hR3 q.1 q.2 Φ u
      (qsmall_mono ((min_le_left _ _).trans (min_le_right _ _)) 9 q.1 (hQs q _ hΦ))
      (qsmall_mono ((min_le_left _ _).trans (min_le_right _ _)) 9 q.1 (hQs q _ hΦ')) f

end WalkFamilies
end CoreLean

end
