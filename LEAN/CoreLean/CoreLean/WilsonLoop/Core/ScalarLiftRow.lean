module

public import CoreLean.WilsonLoop.Core.AverageDivergence
public import CoreLean.WilsonLoop.Core.OneRunProjection
public import CoreLean.WilsonLoop.Core.ScalarGalerkin
import CoreLean.WilsonLoop.Core.RegularAverages
import CoreLean.WilsonLoop.Core.ResidualBounds

/-!
# The lifted row of the coarse scalar propagator

For a source `f = (f₁, f₂)` on a block `w` of the finer run B, the scalar Galerkin estimate uses
`G'_A χ_A Q'₁(D*_U f₁ + ℓ⁻¹ f₂)`, with the scalar propagator `G'_A` of the coarser run A. By the
average of a divergence this is `G'_A(D*_Ũ g + r)` with `g` of size `‖f‖` and `r` of size
`ℓ_w⁻¹ ‖f‖`, both supported near `w`. The bounds of `G'_A` on a value and on a divergence then give
the row.

## Main definitions

* `coarseSites`: the blocks of run A in the indices of run B, also outside the domain of run A.

## Main statements

* `exists_mem_coarseSites`: these blocks cover the lattice of run A.
* `formDist_le_of_dist_le`: a block of run A which the average reads from a block of run B is at
  a bounded distance from it.
* `le_exp_formDist_mul_of_dist_le`: hence the exponential weight costs a constant factor there.
* `norm_restrictQp_le`: the cut average does not increase a local supremum, for transports in `G`.
* `hasBlockKernelBound_coarseSites`: a block estimate of run A in the indices of run B.
* `HasScalarRunBounds.norm_Gp_divergence_add_le`: the propagator of run A on a divergence and a
  value, in the same indices.
* `exists_lift_bound`: the lifted row, from the bounds of run A alone.

## Implementation notes

The source estimates the lifted row by summing the kernel of `G'_A` against the lift. Here the
estimate of `G'_A` on a divergence replaces the sum, and the finite range of `g` and `r` gives the
exponential factor of the lift.

## References

Supplement `prop:data-operators`(i), `lem:divergence-relations`, `def:two-local-sequences`,
[WL] `eq:lift-tails`, `eq:shared-shells`, Core `thm:propagators`(iv).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.Lattices.SeqDom.IsLocalShift

open SequenceAverages SequenceOperators MultiscaleAverages SFBounds SmallFieldBlocks
  SmallFieldDecay PairConcrete WalkLocal WilsonLoop Real

variable {S : SeqDom} {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)
local notation "Fine[" A "]" => Site (SequenceAverages.N0 A)

/-! ### The blocks of run A in the indices of run B -/

section Blocks

variable (s : S.IsLocalShift)

/-- The block of run A centred at the position of a determining point of run B, also outside the
domain of run A ([WL] `eq:shared-shells`). It is empty if run A has no determining point there. -/
def coarseSites (v : detB s.fine.toDomSeq) : Set Fine[S] :=
  blockUnion S {y | y ∈ detB S.toDomSeq ∧ S.ef y = s.fine.ef v}

/-- The blocks of run A cover its lattice (Supplement `def:two-local-sequences`). -/
theorem exists_mem_coarseSites (x : Fine[S]) :
    ∃ v : detB s.fine.toDomSeq, x ∈ s.coarseSites v := by
  have hy := bc_mem_detB S x
  obtain ⟨v, hv⟩ := s.exists_fine_index hy
  exact ⟨v, _, ⟨hy, hv.symm⟩, mem_blk_bc S x⟩

variable {s} in
/-- If a site of a block `w` of run B is within three spacings of a site of a block `v` of run A,
then the two blocks are at a bounded distance. The average of a divergence reads only such sites
(Supplement `lem:divergence-relations`). -/
theorem formDist_le_of_dist_le {v w : detB s.fine.toDomSeq}
    {x : Fine[S]} {z : Fine[s.fine]} (hx : x ∈ s.coarseSites v) (hz : z ∈ s.fineSites w)
    (hd : dist (s.fine.ef z) (S.ef x) ≤ 3 * sp S.L S.k 0) :
    s.formDist v w ≤ 16 := by
  obtain ⟨y, ⟨hy, hyv⟩, hx⟩ := hx
  have h₁ : S.toContSeq.dd (s.fine.ef v) (S.ef x) ≤ 2 := by
    rw [← hyv]
    change S.dF y x ≤ _
    rw [S.dF_comm, ← (sc_mem_blk S.toDomSeq hy hx).2]
    exact SFBounds.dF_bc_le S x
  have h₂ : S.toContSeq.dd (S.ef x) (s.fine.ef z) ≤ 12 := by
    have ha : 0 < S.toContSeq.a 0 := S.toContSeq.a_pos 0
    refine (S.toContSeq.dd_le _ _).trans ((inv_mul_le_iff₀ ha).2 ?_)
    have h := Summation.ContSeq.dist1_le_four_dist (S.ef x) (s.fine.ef z)
    rw [dist_comm] at h
    change _ ≤ sp S.L S.k 0 * 12
    linarith
  have h₃ : S.toContSeq.dd (s.fine.ef z) (s.fine.ef w) ≤ 2 := by
    refine (s.dd_le_fine_dd _ _).trans ?_
    change s.fine.dF z w ≤ _
    rw [← (sc_mem_blk s.fine.toDomSeq w.2 hz).2]
    exact SFBounds.dF_bc_le s.fine z
  have h₄ := S.toContSeq.dd_triangle (s.fine.ef v) (S.ef x) (s.fine.ef w)
  have h₅ := S.toContSeq.dd_triangle (S.ef x) (s.fine.ef z) (s.fine.ef w)
  rw [formDist]
  linarith

variable {s} in
/-- The finite range of the average costs a constant factor in the exponential weight of
[WL] `eq:lift-tails`. -/
theorem le_exp_formDist_mul_of_dist_le {v w : detB s.fine.toDomSeq} {x : Fine[S]}
    {z : Fine[s.fine]} (hx : x ∈ s.coarseSites v) (hz : z ∈ s.fineSites w)
    (hd : dist (s.fine.ef z) (S.ef x) ≤ 3 * sp S.L S.k 0) {δ M : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) 1)
    (hM : 0 ≤ M) : M ≤ exp 16 * exp (-(δ * s.formDist v w)) * M := by
  refine le_mul_of_one_le_left hM ?_
  rw [← exp_add]
  refine one_le_exp ?_
  have h := mul_le_mul hδ.2 (formDist_le_of_dist_le hx hz hd)
    (s.isShellDist_form.nonneg v w) zero_le_one
  linarith

/-- The value component of a source on one block of run B, with the spacing of the block undone
(Supplement `eq:scalar-defect-sources`). -/
theorem norm_inv_spacing_smul_le {w : detB s.fine.toDomSeq} {z : Fine[s.fine]}
    (hz : z ∈ s.fineSites w) {Z : Mat} {M : ℝ} (hZ : ‖Z‖ ≤ M) :
    ‖(sp S.L s.fine.k (s.fine.toDomSeq.sc z) : ℂ)⁻¹ • Z‖ ≤ (s.formSpacing w)⁻¹ * M := by
  have hℓ : 0 < s.formSpacing w := SeqDom.sp_pos S.Lpos _
  have h : ‖(sp S.L s.fine.k (s.fine.toDomSeq.sc z) : ℂ)‖ = s.formSpacing w := by
    rw [(sc_mem_blk s.fine.toDomSeq w.2 hz).1, Complex.norm_real]
    exact norm_of_nonneg hℓ.le
  rw [norm_smul, norm_inv, h]
  exact mul_le_mul_of_nonneg_left hZ (inv_nonneg.2 hℓ.le)

/-- The cut first average of a scalar is at most its supremum within three spacings of run A, if
the transports over the blocks of the domain of run A are in the gauge group (Supplement
`prop:data-operators`(i)). -/
theorem norm_restrictQp_le {U : Config N (SequenceAverages.N0 s.fine)}
    (ht : ∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
      y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
      ∀ p, RelativeAverage.trans U (up (hS S) S.mT (S.k + 1) 0 y) (hS S) p ∈ G.carrier)
    {v : Form0 N (SequenceAverages.N0 s.fine)} {x : Fine[S]} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ z, dist (s.fine.ef z) (S.ef x) ≤ 3 * sp S.L S.k 0 → ‖v z‖ ≤ M) :
    ‖s.restrictQp U v x‖ ≤ M := by
  by_cases hx : x ∈ s.dir
  swap
  · have h₀ : s.restrictQp U v x = 0 := Set.indicator_of_notMem hx _
    rwa [h₀, norm_zero]
  obtain ⟨y, rfl⟩ := (Site.castEquiv (nn_succ_succ (hS S) S.mT S.k 0)).surjective x
  rw [Site.castEquiv_apply] at hx hv ⊢
  have he : s.restrictQp U v (y.cast (nn_succ_succ (hS S) S.mT S.k 0)) =
      QpStep (hS S) S.mT (S.k + 1) 0 U v y := by
    refine (Set.indicator_of_mem hx _).trans ?_
    rw [firstQp_apply]
    exact Form0.castₗ_apply_cast _ _ _
  rw [he]
  refine norm_QpStep_le_of_isU_trans (fun p ↦ G.unitary _ (ht y hx p)) fun p ↦ ?_
  refine hv _ (s.dist_ef_cast_le_of_dinf_up ?_)
  exact (GridMaps.dinf_ofs_self_le _ fun l ↦ abs_le.mpr (BlockPaths.offP_inM _ p l)).trans
    (by omega)

variable {s} in
/-- A block estimate of run A, in the indices of run B and the distance and spacings common to the
two runs. The output is on the shared blocks and the source on any block of run A (Supplement
`prop:data-operators`(i)). -/
theorem hasBlockKernelBound_coarseSites {F : Type*} [NormedAddCommGroup F] [Module ℂ F]
    {T : (Fine[S] → F) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)} {C r δ : ℝ} (n : ℕ) (hC : 0 ≤ C)
    (hr : δ ≤ r)
    (hT : ∀ w ∈ detB S.toDomSeq, ∀ f : Fine[S] → F, ∀ M : ℝ, 0 ≤ M →
      Function.support f ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w) → (∀ z, ‖f z‖ ≤ M) →
      ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
        ‖T f x‖ ≤ C * sp S.L S.k (S.toDomSeq.sc y) ^ n * exp (-(r * S.dF y w)) * M) :
    HasBlockKernelBound s.sharedSites s.coarseSites T
      (fun y v ↦ C * s.formSpacing y ^ n * exp (-(δ * s.formDist y v))) := by
  intro y v x hx f hf M hM hfM
  have hℓ : 0 < s.formSpacing y := SeqDom.sp_pos S.Lpos _
  have hfM' (z) : ‖f z‖ ≤ M := by
    by_cases hz : f z = 0
    · rwa [hz, norm_zero]
    · exact hfM z (hf hz)
  by_cases hv : ∃ w ∈ detB S.toDomSeq, S.ef w = s.fine.ef v
  swap
  · have h₀ : f = 0 := by
      funext z
      by_contra hz
      obtain ⟨w, hw, -⟩ := hf hz
      exact hv ⟨w, hw.1, hw.2⟩
    rw [h₀, map_zero, Pi.zero_apply, norm_zero]
    positivity
  obtain ⟨w, hw, hwv⟩ := hv
  have hsupp : Function.support f ⊆ ↑(Blk S.toDomSeq (S.toDomSeq.sc w) w) := by
    intro z hz
    obtain ⟨w', hw', hz⟩ := hf hz
    rwa [GridMaps.ef_inj (hwv.trans hw'.2.symm)]
  obtain ⟨p, hp, hpy, hx⟩ := hx
  have hsp := s.isBlockIndex_coarse.spacing (i := y) ⟨hp, hpy⟩
  refine (hT w hw f M hM hsupp hfM' p (BD_sub S s.dir hp) x hx).trans ?_
  have hd : s.formDist y v = S.dF p w := by rw [formDist, ← hpy, ← hwv]; rfl
  simp only [← hsp, hd]
  have := S.dF_nonneg p w
  gcongr

variable {s} in
/-- The scalar propagator of run A on a divergence and a value which are bounded on each of its
blocks by a multiple of `m` (Supplement `prop:data-operators`(i)). Both estimates of run A are in
`HasScalarRunBounds`. -/
theorem _root_.CoreLean.WilsonLoop.HasScalarRunBounds.norm_Gp_divergence_add_le [NeZero N]
    {hG : G.LieInput} {V : Config N (SequenceAverages.N0 S)} {r C δ : ℝ}
    (h : HasScalarRunBounds S hG V s.dir r C) (hC : 0 ≤ C) (hr : δ ≤ r)
    {g : Form1 N (SequenceAverages.N0 S)} {q : Form0 N (SequenceAverages.N0 S)} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {m : detB s.fine.toDomSeq → ℝ} (hm : ∀ v, 0 ≤ m v)
    (hg : ∀ v, ∀ x ∈ s.coarseSites v, ∀ μ, ‖g μ x‖ ≤ a * m v)
    (hq : ∀ v, ∀ x ∈ s.coarseSites v, ‖q x‖ ≤ b * m v)
    {y : detB s.fine.toDomSeq} {x : Fine[S]} (hx : x ∈ s.sharedSites y) :
    ‖Gp S hG (fun _ ↦ True) logM V 1 s.dir (Ds1 (aC S) V g + q) x‖ ≤
      ∑ v, C * exp (-(δ * s.formDist y v)) *
        (a * s.formSpacing y + b * s.formSpacing y ^ 2) * m v := by
  let GA := Gp S hG (fun _ ↦ True) logM V 1 s.dir
  let T : (Fine[S] → Fin 4 → Mat) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S) :=
    { toFun := fun F ↦ GA (Ds1L (aC S) V (Function.swap F))
      map_add' := fun F F' ↦ by rw [← map_add, ← map_add]; rfl
      map_smul' := fun c F ↦ by rw [RingHom.id_apply, ← map_smul, ← map_smul]; rfl }
  have hT := hasBlockKernelBound_coarseSites (s := s) (T := T) 1 hC hr
    fun w hw F M hM hF hFM y hy x hx ↦ by
      rw [pow_one]
      exact h.divergence w hw (Function.swap F) M hM
        (fun μ z hz ↦ hF fun h₀ ↦ hz (congrFun h₀ μ))
        (fun μ z ↦ (norm_le_pi_norm _ μ).trans (hFM z)) y hy x hx
  have hV := hasBlockKernelBound_coarseSites (s := s) (T := GA) 2 hC hr h.value
  have h₁ := hT.norm_le_sum_of_cover s.exists_mem_coarseSites (f := Function.swap g)
    (fun v ↦ mul_nonneg ha (hm v))
    (fun v x hx ↦ (pi_norm_le_iff_of_nonneg (mul_nonneg ha (hm v))).2 (hg v x hx)) hx
  have h₂ := hV.norm_le_sum_of_cover s.exists_mem_coarseSites
    (fun v ↦ mul_nonneg hb (hm v)) hq hx
  rw [map_add]
  refine ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

end Blocks

/-! ### The lifted row -/

variable [NeZero N]

/-- **The lifted row of run A's scalar propagator**, the second estimate of
`HasScalarPropagatorBounds`. The bounds of run A are assumed here (expected from Core
`thm:propagators`(iv) on the local cubes), as is that the one-step transports over its domain are in
the gauge group (expected from Core `prop:relative-average`). The field of run B is small near the
cut at a scale `j` at most one below the last layer. The threshold `c` and the constant `C₀` depend
on `N` and `L = 2h + 1` only. Supplement `prop:data-operators`(i), [WL] `eq:lift-tails`. -/
theorem exists_lift_bound (h : ℕ) : ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧
    ∀ (S : SeqDom), hS S = h → ∀ (s : S.IsLocalShift) (G : GaugeGroup N) (hG : G.LieInput) (j : ℕ)
      (U : Config N (SequenceAverages.N0 s.fine)), s.IsSmallNearCut G U j c →
      (∀ x, s.fine.toDomSeq.sc x ≤ j + 1) →
      (∀ y : Site (nn (hS S) S.mT (S.k + 1) 1),
        y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
        ∀ p, RelativeAverage.trans U (up (hS S) S.mT (S.k + 1) 0 y) (hS S) p ∈ G.carrier) →
      ∀ r C δ : ℝ, 0 ≤ C → δ ∈ Set.Icc (0 : ℝ) 1 → δ ≤ r →
      HasScalarRunBounds S hG (firstAverage (fun _ ↦ True) logM U) s.dir r C →
      HasBlockKernelBound s.sharedSites s.fineSites
        (Gp S hG (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U) 1 s.dir ∘ₗ
          s.restrictQpLinear U ∘ₗ s.scalarSourceMap U)
        (fun y w ↦ C₀ * C * ∑ v, exp (-(δ * s.formDist v w)) *
          ((s.formSpacing y + s.formSpacing y ^ 2 / s.formSpacing w) *
            exp (-(δ * s.formDist y v)))) := by
  obtain ⟨c, C₁, hc, hC₁, hdiv⟩ := exists_restrictQp_Ds1_eq (N := N) h
  let L : ℝ := (2 * h + 1 : ℕ)
  let A : ℝ := exp 16
  have hL : 0 < L := by positivity
  refine ⟨c, (C₁ + C₁ * L + 1) * A, hc, by positivity, ?_⟩
  intro S hSh s G hG j U hU hsc ht r C δ hC hδ hr hrun y w x hx f hf M hM hfM
  have hSL : (S.L : ℝ) = L := by rw [L_eq S, hSh]
  have hℓ (v) : 0 < s.formSpacing v := SeqDom.sp_pos S.Lpos _
  have hℓy := hℓ y
  have hℓw := hℓ w
  have hsp : 0 < sp S.L s.fine.k j := Lattices.sp_pos S.Lpos j
  -- the two components of the source
  let f₁ : Form1 N (SequenceAverages.N0 s.fine) := fun μ z ↦ (f z).1 μ
  let f₀ : Form0 N (SequenceAverages.N0 s.fine) := fun z ↦
    (sp S.L s.fine.k (s.fine.toDomSeq.sc z) : ℂ)⁻¹ • (f z).2
  obtain ⟨g, q, hgq, hb⟩ := hdiv S hSh s G j U hU f₁
  let q' : Form0 N (SequenceAverages.N0 S) := q + s.restrictQp U f₀
  have hsplit : s.restrictQpLinear U (s.scalarSourceMap U f) =
      s.restrictQp U (Ds1 (aC s.fine) U f₁) + s.restrictQp U f₀ :=
    map_add (s.restrictQpLinear U) _ _
  -- the source near a block of run A
  let m (v : detB s.fine.toDomSeq) : ℝ := A * exp (-(δ * s.formDist v w)) * M
  have hm (v) : 0 ≤ m v := by positivity
  have hnear {v} {x : Fine[S]} (hx : x ∈ s.coarseSites v) {z} (hz : f z ≠ 0)
      (hd : dist (s.fine.ef z) (S.ef x) ≤ 3 * sp S.L S.k 0) : ‖f z‖ ≤ m v :=
    (hfM z (hf hz)).trans (le_exp_formDist_mul_of_dist_le hx (hf hz) hd hδ hM)
  have hf₁ {v} {x : Fine[S]} (hx : x ∈ s.coarseSites v) (μ z)
      (hd : dist (s.fine.ef z) (S.ef x) ≤ 3 * sp S.L S.k 0) : ‖f₁ μ z‖ ≤ m v := by
    by_cases hz : f z = 0
    · simpa [f₁, hz] using hm v
    · exact ((norm_le_pi_norm _ μ).trans (norm_fst_le _)).trans (hnear hx hz hd)
  have hf₀ {v} {x : Fine[S]} (hx : x ∈ s.coarseSites v) (z)
      (hd : dist (s.fine.ef z) (S.ef x) ≤ 3 * sp S.L S.k 0) :
      ‖f₀ z‖ ≤ (s.formSpacing w)⁻¹ * m v := by
    by_cases hz : f z = 0
    · have := hm v
      simp only [f₀, hz, Prod.snd_zero, smul_zero, norm_zero]
      positivity
    · exact s.norm_inv_spacing_smul_le (hf hz) ((norm_snd_le _).trans (hnear hx hz hd))
  have hspw : (sp S.L s.fine.k j)⁻¹ ≤ L * (s.formSpacing w)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hℓw, inv_mul_le_iff₀ hsp, mul_comm, ← hSL, ← SeqDom.sp_succ]
    exact s.fine.sp_mono (hsc w)
  have hq (v) (x) (hx : x ∈ s.coarseSites v) :
      ‖q' x‖ ≤ (C₁ * L + 1) * (s.formSpacing w)⁻¹ * m v := by
    have := hm v
    calc ‖q' x‖ ≤ C₁ * (sp S.L s.fine.k j)⁻¹ * m v + (s.formSpacing w)⁻¹ * m v :=
          (norm_add_le _ _).trans (add_le_add (hb x _ (hm v) (hf₁ hx)).2
            (s.norm_restrictQp_le ht (by positivity) (hf₀ hx)))
      _ ≤ C₁ * (L * (s.formSpacing w)⁻¹) * m v + (s.formSpacing w)⁻¹ * m v := by gcongr
      _ = _ := by ring
  have hsum := hrun.norm_Gp_divergence_add_le hC hr hC₁.le (by positivity) hm
    (fun v x hx ↦ (hb x _ (hm v) (hf₁ hx)).1) hq hx
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hsplit, hgq, map_add, Gp_indicator, ← map_add,
    add_assoc]
  refine hsum.trans ?_
  dsimp only
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  let E := exp (-(δ * s.formDist v w)) * exp (-(δ * s.formDist y v))
  calc _ = C * A * M * E * (C₁ * s.formSpacing y +
        (C₁ * L + 1) * (s.formSpacing y ^ 2 / s.formSpacing w)) := by
        simp only [m, E]; ring
    _ ≤ C * A * M * E * ((C₁ + C₁ * L + 1) *
        (s.formSpacing y + s.formSpacing y ^ 2 / s.formSpacing w)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h₃ : 0 ≤ s.formSpacing y ^ 2 / s.formSpacing w := by positivity
        have h₄ : 0 ≤ C₁ * L := by positivity
        nlinarith [mul_nonneg hC₁.le h₃, mul_nonneg h₄ hℓy.le]
    _ = _ := by simp only [E]; ring

end CoreLean.Lattices.SeqDom.IsLocalShift
