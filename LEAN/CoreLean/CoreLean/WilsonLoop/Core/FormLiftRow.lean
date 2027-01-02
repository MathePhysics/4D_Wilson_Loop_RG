module

public import CoreLean.WilsonLoop.Core.AverageDivergence
public import CoreLean.WilsonLoop.Core.OneRunForm
import CoreLean.GWB2c
import CoreLean.WilsonLoop.Core.FormLiftGradientSmall
import CoreLean.WilsonLoop.Core.ResidualBounds
import CoreLean.WilsonLoop.Core.SmallOnCharts
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.StraightLiftLocalBounds

/-!
# The lifted row of the coarse one-form propagator

For the sources `f = (s₂, s₁, ℓ s₀)` on a block `w` of the finer run B, the one-form Galerkin
estimate uses `G_A 𝓛ᵀ(D_U s₂ + ∇ᵀ_U s₁ + s₀)`, with the one-form propagator `G_A` of the coarser
run A. The first two sources are together of the form `∇ᵀ_U t`. The transposed lift maps them to
`∇ᵀ_Ũ t' + r`, with `t'` of size `‖f‖` and `r` of size `ℓ_w⁻¹ ‖f‖`, both supported near `w`. The
bounds of `G_A` on a source in divergence form and on a bounded source then give the row.

## Main statements

* `exists_norm_faceN_sub_le_of_isSmallNearCut`: the diagonal face estimate at a small field.
* `exists_norm_straightLiftT_le_of_gauge`, `exists_norm_firstLiftT_le`: the transposed lift of a
  bounded form, near one site and for the two runs.
* `dd_le_of_dist_le`: a block of run A which the lift reads from a block of run B is at a bounded
  distance from it.
* `HasFormRunBounds.norm_GsD_gradUT_add_le`: the propagator of run A on a source in divergence form
  and a bounded source, from their suprema on its blocks.
* `exists_firstLiftT_formSourceMap_eq`: the transposed lift of the three sources of the defect.
* `exists_formLift_bound`: the lifted row, from the bounds of run A alone.

## Implementation notes

The source sums the kernel of `G_A` against the lift. Here the estimate of `G_A` on a source in
divergence form replaces the sum, and the finite range of `t'` and `r` gives the exponential factor
of the lift. Every determining point of run A is one of run B, so the sum over the blocks of run A
is part of the sum over those of run B.

## References

Supplement `lem:form-lift`, `prop:form-galerkin`, `def:two-local-sequences`, [WL] `eq:lift-tails`,
`eq:shared-shells`, Core `thm:propagators`(viii).
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Blocks Lattices LatticePaths MultiscaleAverages SmallFieldDecay WilsonLoop in
/-- **The transposed lift of a bounded form, at a field near `1` around one site in some gauge**
(Supplement `lem:form-lift`(ii), (iv)). Only the links within `5L` of the centre of the block of `y`
enter. The cut `D` may be any set of sites. -/
theorem MultiscaleAverages.exists_norm_straightLiftT_le_of_gauge (N h : ℕ) [NeZero N] :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ {m k j : ℕ} (hj : j < k), 4 * h + 4 ≤ nn h m k j →
      ∀ {D : Site (nn h m k (j + 1)) → Prop} {W : Config N (nn h m k j)}
        {u : Site (nn h m k j) → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ z, IsU (u z)) →
      ∀ (y : Site (nn h m k (j + 1))) {ε : ℝ}, 0 ≤ ε → ε ≤ c →
      (∀ b ∈ bondsIn (siteBox (up h m k j y) (5 * (2 * h + 1))), IsU (W.gauge u b.1 b.2) ∧
        ‖(W.gauge u b.1 b.2 : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ε) →
      ∀ {g : Form1 N (nn h m k j)} {M : ℝ}, 0 ≤ M →
      (∀ ν z, dinf z (up h m k j y) ≤ 5 * (2 * h + 1) → ‖g ν z‖ ≤ M) →
      ∀ μ, ‖straightLiftT W hj D g μ y‖ ≤ C * M := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_straightLiftT_sub_le_on_box N h
  set K : ℝ := 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * 4
  have hK : 0 ≤ K := by positivity
  refine ⟨min c (1 / (K + 1)), C, by positivity, hC, ?_⟩
  intro m k j hj hn D W u hu y ε hε hεc hW g M hM hg μ
  have hs : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * (4 * ε) ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (hεc.trans (min_le_right _ _))
    linarith
  have key := (H hj hn (D := D) (W' := W.gauge u) y hε (hεc.trans (min_le_left _ _)) le_rfl
    (fun b hb ↦ ⟨(hW b hb).1, (hW b hb).1, (hW b hb).2, (hW b hb).2, by simp⟩) (g := AdF1 u g) hM
    (fun κ z hz ↦ (SupportCont.opNorm_Ad_unitary (hu z) _).trans_le (hg κ z (by omega))) μ).1
  rwa [straightLiftT_gauge_of_near hj hn hu y hε hs hW, SupportCont.opNorm_Ad_unitary (hu _)] at key

namespace Lattices.SeqDom.IsLocalShift

open LatticePaths SequenceAverages SequenceOperators MultiscaleAverages SFBounds SmallFieldBlocks
  SmallFieldDecay PairConcrete WalkLocal WilsonLoop Transports CompressedInverse RetainedUnit
  RelativeAverage RegularAverages Real

variable {S : SeqDom} {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Mat)
local notation "Fine[" A "]" => Site (SequenceAverages.N0 A)

/-! ### The lift at a field which is small near the cut -/

/-- **The diagonal face estimate** (Supplement `lem:form-lift`(i)) over the blocks of the cut-off
domain, for a field which is small near it. The threshold depends on `N` and `L = 2h + 1` only. -/
theorem exists_norm_faceN_sub_le_of_isSmallNearCut [NeZero N] (h : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ (S : SeqDom), hS S = h → ∀ (s : S.IsLocalShift) (G : GaugeGroup N) (j : ℕ)
      (U : Config N (SequenceAverages.N0 s.fine)), s.IsSmallNearCut G U j c →
    ∀ (ν : Fin 4) (y : Site (nn (hS S) S.mT (S.k + 1) 1)),
      y.cast (nn_succ_succ (hS S) S.mT S.k 0) ∈ s.dir →
      ‖((2 * hS S + 1 : ℕ) : ℂ) • faceN U ν y (Nat.succ_pos S.k) - 1‖ ≤ 1 / 8 := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_faceN_sub_le_of_gauge N h
  have hL := Lr_pos h
  let K : ℝ := 2 ^ 10 * Lr h + 2 ^ 6 * Lr h * C * 4
  have hK : 0 < K := by positivity
  refine ⟨min 1 (min (c / 4) K⁻¹), by positivity, ?_⟩
  intro S hSh s G j U hU ν y hy
  subst hSh
  set α := min 1 (min (c / 4) K⁻¹)
  have hα : 0 < α := by positivity
  have hα₁ : α ≤ 1 := min_le_left _ _
  have hαc : 4 * α ≤ c := by
    linarith [(min_le_right 1 (min (c / 4) K⁻¹)).trans (min_le_left _ _)]
  have hαK : K * α ≤ 1 := (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_right _ _)) hK.le).trans_eq (mul_inv_cancel₀ hK.ne')
  have hp : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  obtain ⟨Q, hs, hQ⟩ := hU.small
  have hbox {z} (hz : z ∈ boxR (up (hS S) S.mT (S.k + 1) 0 y) (loD (hS S)) (hiD (hS S) ν ν)) :
      z ∈ Q := by
    refine hQ _ hy z ((s.dist_fine_ef_le_of_dinf_up_le (j := 2)
      ((dinf_le_of_mem_plaqBox_up hz).trans (by omega))).trans ?_)
    have h₁ : a0 S ≤ sp S.L s.fine.k (j + 1) := by
      rw [show a0 S = sp S.L s.fine.k 1 by rw [s.a0_eq_mul_a0_fine, sp, pow_one]]
      exact s.fine.sp_mono (by omega)
    have := a0_pos S
    push_cast
    linarith
  obtain ⟨u, A, hu, hA, he, hb, -⟩ := hs.exists_exp_chart
  have hP := (BlockHolonomies.plaqBoundHS_gauge_iff (u := u) (G := G) (fun x _ ↦ hu x)).2
    (hs.plaqBoundHS_of_le hα₁)
  have hω : (2 + 2 * 1) * α / ((S.L : ℝ) ^ j) ^ 2 ≤ 4 * α :=
    (div_le_self (by positivity) (one_le_pow₀ hp)).trans_eq (by ring)
  have hmem {κ z} (hz : BoxBond (up (hS S) S.mT (S.k + 1) 0 y) (hS S) ν κ z) :=
    mem_boxR_of_boxBond hz
  have h₁ : 0 ≤ 2 ^ 6 * Lr (hS S) * C * 4 * α := by positivity
  have h₂ : 0 ≤ 2 ^ 10 * Lr (hS S) * α := by positivity
  have h₃ : K * α = 2 ^ 10 * Lr (hS S) * α + 2 ^ 6 * Lr (hS S) * C * 4 * α := by
    simp only [K]; ring
  refine H (m := S.mT) (k := S.k + 1) (j := 0) (Nat.succ_pos S.k) (hU.four_le 0) U ν y u
    (α := α) (ω := 4 * α) (fun z ↦ G.unitary _ (hu z)) (fun κ z hz ↦ ?_) hα.le (by positivity) hαc
    (by linarith) (by linarith) (fun κ z hz ↦ ⟨A κ z, he κ z (hbox (hmem hz).1) (hbox (hmem hz).2),
      ?_⟩) fun ρ κ z hz ↦ (hP ρ κ z ⟨hbox hz.1, hbox hz.2.1, hbox hz.2.2.1, hbox hz.2.2.2⟩).trans hω
  · exact (congrArg IsU (he κ z (hbox (hmem hz).1) (hbox (hmem hz).2))).mpr
      (isU_expU_I_smul (hA κ z).1)
  · refine (le_mul_of_one_le_left (norm_nonneg _) hp).trans ?_
    exact hb κ z (hbox (hmem hz).1) (hbox (hmem hz).2)

/-- **The transposed lift of a bounded form** (the value part of Supplement `lem:form-lift`(ii),
(iv)). If the field of run B is small near the cut and `‖g‖ ≤ M` within `6a₀` of a site `x`, with
the spacing `a₀` of run A, then `‖(χ_A𝓛ᵀg)(x)‖ ≤ C M`. The threshold and `C` depend on `N` and
`L = 2h + 1` only. -/
theorem exists_norm_firstLiftT_le [NeZero N] (h : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
    ∀ (S : SeqDom), hS S = h → ∀ (s : S.IsLocalShift) (G : GaugeGroup N) (j : ℕ)
      (U : Config N (SequenceAverages.N0 s.fine)), s.IsSmallNearCut G U j c →
    ∀ (g : Form1 N (SequenceAverages.N0 s.fine)) (x : Fine[S]) (M : ℝ), 0 ≤ M →
      (∀ ν z, dist (s.fine.ef z) (S.ef x) ≤ 6 * sp S.L S.k 0 → ‖g ν z‖ ≤ M) →
      ∀ μ, ‖s.firstLiftT U g μ x‖ ≤ C * M := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_straightLiftT_le_of_gauge N h
  refine ⟨min 1 c, C, by positivity, hC, ?_⟩
  intro S hSh s G j U hU g x M hM hg μ
  subst hSh
  have hp : (1 : ℝ) ≤ (S.L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hα : 0 < min 1 c := by positivity
  by_cases hx : (μ, x) ∈ Form1.bondsIn (· ∈ s.dir)
  swap
  · rw [show s.firstLiftT U g μ x = 0 from Form1.restrictOn_apply_of_notMem _ hx, norm_zero]
    positivity
  obtain ⟨u, hu, hnear⟩ := hU.exists_gauge ((min_le_left _ _).trans one_le_two)
  obtain ⟨w, rfl⟩ := (Site.castEquiv (nn_succ_succ (hS S) S.mT S.k 0)).surjective x
  rw [Site.castEquiv_apply] at hx hg ⊢
  refine (congrArg norm (s.firstLiftT_apply_cast U g hx)).trans_le ?_
  refine H (m := S.mT) (k := S.k + 1) (j := 0) (Nat.succ_pos S.k) (hU.four_le 0)
    (fun z ↦ G.unitary _ (hu z)) w (ε := min 1 c / (S.L : ℝ) ^ j) (by positivity)
    ((div_le_self hα.le hp).trans (min_le_right _ _)) (fun b hb ↦ hnear w hx.1 b (bondsIn_mono
      (fun _ hz ↦ mem_siteBox.2 ((mem_siteBox.1 hz).trans (by omega))) hb)) hM
    (fun κ z hz ↦ hg κ z ((s.dist_fine_ef_le_of_dinf_up_le (j := 5) hz).trans ?_)) μ
  rw [sp, pow_zero, one_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (a0_pos S).le

/-! ### The blocks which the lift reads -/

section Blocks

variable (s : S.IsLocalShift)

/-- If a site of a block `w` of run B is within `n` spacings of a site of a block `p` of run A, then
the two blocks are at a bounded distance ([WL] `eq:lift-tails`). -/
theorem dd_le_of_dist_le {p : Fine[S]} (hp : p ∈ detB S.toDomSeq) {w : detB s.fine.toDomSeq}
    {x : Fine[S]} (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc p) p) {z : Fine[s.fine]}
    (hz : z ∈ s.fineSites w) {n : ℝ} (hd : dist (s.fine.ef z) (S.ef x) ≤ n * sp S.L S.k 0) :
    S.toContSeq.dd (S.ef p) (s.fine.ef w) ≤ 4 + 4 * n := by
  have h₁ : S.toContSeq.dd (S.ef p) (S.ef x) ≤ 2 := by
    change S.dF p x ≤ _
    rw [S.dF_comm, ← (sc_mem_blk S.toDomSeq hp hx).2]
    exact SFBounds.dF_bc_le S x
  have h₂ : S.toContSeq.dd (S.ef x) (s.fine.ef z) ≤ 4 * n := by
    have ha : 0 < S.toContSeq.a 0 := S.toContSeq.a_pos 0
    refine (S.toContSeq.dd_le _ _).trans ((inv_mul_le_iff₀ ha).2 ?_)
    have h := Summation.ContSeq.dist1_le_four_dist (S.ef x) (s.fine.ef z)
    rw [dist_comm] at h
    change _ ≤ sp S.L S.k 0 * (4 * n)
    linarith
  have h₃ : S.toContSeq.dd (s.fine.ef z) (s.fine.ef w) ≤ 2 := by
    refine (s.dd_le_fine_dd _ _).trans ?_
    change s.fine.dF z w ≤ _
    rw [← (sc_mem_blk s.fine.toDomSeq w.2 hz).2]
    exact SFBounds.dF_bc_le s.fine z
  have h₄ := S.toContSeq.dd_triangle (S.ef p) (S.ef x) (s.fine.ef w)
  have h₅ := S.toContSeq.dd_triangle (S.ef x) (s.fine.ef z) (s.fine.ef w)
  linarith

/-- A sum over the determining points of run A is at most the sum over those of run B, for a
nonnegative function of the position ([WL] `eq:shared-shells`). -/
theorem sum_detB_le_sum_fine {F : Tor (ellT S.L S.mT) → ℝ} (hF : ∀ z, 0 ≤ F z) :
    ∑ p : detB S.toDomSeq, F (S.ef p) ≤ ∑ v : detB s.fine.toDomSeq, F (s.fine.ef v) := by
  choose φ hφ using fun p : detB S.toDomSeq ↦ s.exists_fine_index p.2
  have hi : Function.Injective φ := fun p q hpq ↦ Subtype.ext
    (GridMaps.ef_inj ((hφ p).symm.trans
      ((congrArg (fun v : detB s.fine.toDomSeq ↦ s.fine.ef v) hpq).trans (hφ q))))
  calc ∑ p : detB S.toDomSeq, F (S.ef p) = ∑ p, F (s.fine.ef (φ p)) :=
        Finset.sum_congr rfl fun p _ ↦ by rw [hφ p]
    _ = ∑ v ∈ Finset.univ.map ⟨φ, hi⟩, F (s.fine.ef v) := by rw [Finset.sum_map]; rfl
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ hF _

end Blocks

/-! ### The propagator of run A -/

/-- The one-form propagator of one run on a source in divergence form and a bounded source, from
their suprema on its blocks. Both estimates of the run are in `HasFormRunBounds` (Supplement
`prop:form-galerkin`). -/
theorem _root_.CoreLean.WilsonLoop.HasFormRunBounds.norm_GsD_gradUT_add_le [NeZero N]
    {hG : G.LieInput} {V : Config N (SequenceAverages.N0 S)} {D : Set Fine[S]} {r C : ℝ}
    (h : HasFormRunBounds S hG V D r C)
    {t : Form2 N (SequenceAverages.N0 S)} {q : Form1 N (SequenceAverages.N0 S)} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) {m : detB S.toDomSeq → ℝ} (hm : ∀ p, 0 ≤ m p)
    (ht : ∀ p : detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc p) p, ∀ μ ν,
      ‖t μ ν x‖ ≤ a * m p)
    (hq : ∀ p : detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc p) p, ∀ μ,
      ‖q μ x‖ ≤ b * m p)
    {y x : Fine[S]} (hy : y ∈ detB S.toDomSeq) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y)
    (μ : Fin 4) :
    ‖GsD S hG (fun _ ↦ True) logM V 1 D (aC_ne S) (gradUT (aC S) V t + q) μ x‖ ≤
      ∑ p : detB S.toDomSeq, C * Real.exp (-(r * S.dF y p)) *
        (a * sp S.L S.k (S.toDomSeq.sc y) + b * sp S.L S.k (S.toDomSeq.sc y) ^ 2) * m p := by
  let GA := GsD S hG (fun _ ↦ True) logM V 1 D (aC_ne S)
  let blk (p : detB S.toDomSeq) : Set Fine[S] := ↑(Blk S.toDomSeq (S.toDomSeq.sc p) p)
  have hcov (z : Fine[S]) : ∃ p, z ∈ blk p := ⟨⟨_, bc_mem_detB S z⟩, mem_blk_bc S z⟩
  let T₁ : (Fine[S] → Fin 4 → Fin 4 → Mat) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S) :=
    { toFun := fun F ↦ GA (gradUT (aC S) V fun κ ν z ↦ F z κ ν) μ
      map_add' := fun F F' ↦ by
        rw [← Pi.add_apply, ← map_add]
        exact congrArg (GA · μ) (funext fun ν ↦ map_add (Ds1L (aC S) V) _ _)
      map_smul' := fun c F ↦ by
        rw [RingHom.id_apply, ← Pi.smul_apply, ← map_smul]
        exact congrArg (GA · μ) (funext fun ν ↦ map_smul (Ds1L (aC S) V) c _) }
  let T₂ : (Fine[S] → Fin 4 → Mat) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S) :=
    { toFun := fun F ↦ GA (Function.swap F) μ
      map_add' := fun F F' ↦ by rw [← Pi.add_apply, ← map_add]; rfl
      map_smul' := fun c F ↦ by rw [RingHom.id_apply, ← Pi.smul_apply, ← map_smul]; rfl }
  have hsup {F : Type} [NormedAddCommGroup F] {f : Fine[S] → F} {p} {M : ℝ}
      (hf : Function.support f ⊆ blk p) (hM : 0 ≤ M) (hfM : ∀ z ∈ blk p, ‖f z‖ ≤ M) (z) :
      ‖f z‖ ≤ M := by
    by_cases hz : f z = 0
    · rwa [hz, norm_zero]
    · exact hfM z (hf hz)
  have h₁ : HasBlockKernelBound blk blk T₁ fun y p ↦
      C * sp S.L S.k (S.toDomSeq.sc y) * Real.exp (-(r * S.dF y p)) :=
    fun y p x hx f hf M hM hfM ↦ h.divergence p p.2 (fun κ ν z ↦ f z κ ν) M hM
      (fun κ ν z hz ↦ hf fun h₀ ↦ hz (by simp only [h₀, Pi.zero_apply]))
      (fun κ ν z ↦ ((norm_le_pi_norm _ ν).trans (norm_le_pi_norm _ κ)).trans (hsup hf hM hfM z))
      y y.2 x hx μ
  have h₂ : HasBlockKernelBound blk blk T₂ fun y p ↦
      C * sp S.L S.k (S.toDomSeq.sc y) ^ 2 * Real.exp (-(r * S.dF y p)) :=
    fun y p x hx f hf M hM hfM ↦ h.value p p.2 (Function.swap f) M hM
      (fun κ z hz ↦ hf fun h₀ ↦ hz (congrFun h₀ κ))
      (fun κ z ↦ (norm_le_pi_norm _ κ).trans (hsup hf hM hfM z)) y y.2 x hx μ
  have hx' : x ∈ blk ⟨y, hy⟩ := hx
  have e₁ := h₁.norm_le_sum_of_cover hcov (f := fun z κ ν ↦ t κ ν z)
    (fun p ↦ mul_nonneg ha (hm p)) (fun p z hz ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg ha (hm p))).2 fun κ ↦
        (pi_norm_le_iff_of_nonneg (mul_nonneg ha (hm p))).2 (ht p z hz κ)) hx'
  have e₂ := h₂.norm_le_sum_of_cover hcov (f := Function.swap q)
    (fun p ↦ mul_nonneg hb (hm p)) (fun p z hz ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg hb (hm p))).2 (hq p z hz)) hx'
  rw [map_add, Pi.add_apply, Pi.add_apply]
  refine ((norm_add_le _ _).trans (add_le_add e₁ e₂)).trans_eq ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by ring

/-- The cut to run A's domain does not change the propagator of run A on a form (Core
`def:operators`(iv)): the forms on which it acts vanish on the bonds which leave the domain. -/
private theorem GsD_congr_restrictOn [NeZero N] (hG : G.LieInput)
    (V : Config N (SequenceAverages.N0 S)) (D : Set Fine[S])
    {X Y : Form1 N (SequenceAverages.N0 S)}
    (h : ∀ μ x, (μ, x) ∈ Form1.bondsIn (· ∈ D) → X μ x = Y μ x) :
    GsD S hG (fun _ ↦ True) logM V 1 D (aC_ne S) X =
      GsD S hG (fun _ ↦ True) logM V 1 D (aC_ne S) Y := by
  have hp : piF1 hG D X = piF1 hG D Y := by
    funext μ x
    rw [GridMaps.piF1_apply, GridMaps.piF1_apply]
    split_ifs with hx
    · exact congrArg (piProj hG) (h μ x hx)
    · rfl
  have hc (Z : Form1 N (SequenceAverages.N0 S)) :
      GsD S hG (fun _ ↦ True) logM V 1 D (aC_ne S) (piF1 hG D Z) =
        GsD S hG (fun _ ↦ True) logM V 1 D (aC_ne S) Z := cinv_P (piF1_idem hG D) Z
  rw [← hc, hp, hc]

/-! ### The lifted row -/

section Source

variable (s : S.IsLocalShift) (U : Config N (SequenceAverages.N0 s.fine))

/-- The tensor whose transposed gradient is the sum of the sources `D_U s₂` and `∇ᵀ_U s₁` in
Supplement `prop:form-galerkin`. -/
private def sourceTensor (f : Fine[s.fine] → Mat × (Fin 4 → Fin 4 → Mat) × (Fin 4 → Mat)) :
    Form2 N (SequenceAverages.N0 s.fine) :=
  (fun μ ν z ↦ if μ = ν then -Ad (U μ z) (f (z + unit _ μ)).1 else 0) +
    fun μ ν z ↦ (f z).2.1 μ ν

/-- The bounded source of Supplement `prop:form-galerkin`, with the spacing undone. -/
private def sourceValue (f : Fine[s.fine] → Mat × (Fin 4 → Fin 4 → Mat) × (Fin 4 → Mat)) :
    Form1 N (SequenceAverages.N0 s.fine) :=
  fun ρ z ↦ (sp S.L (S.k + 1) (s.fine.toDomSeq.sc z) : ℂ)⁻¹ • (f z).2.2 ρ

/-- The source of Supplement `prop:form-galerkin` as a divergence and a bounded source. -/
private theorem formSourceMap_eq
    (f : Fine[s.fine] → Mat × (Fin 4 → Fin 4 → Mat) × (Fin 4 → Mat)) :
    s.formSourceMap U f = gradUT (aC s.fine) U (s.sourceTensor U f) + s.sourceValue f := by
  have h : gradUT (aC s.fine) U (s.sourceTensor U f) =
      gradUT (aC s.fine) U (fun μ ν z ↦ if μ = ν then -Ad (U μ z) (f (z + unit _ μ)).1 else 0) +
        gradUT (aC s.fine) U (fun μ ν z ↦ (f z).2.1 μ ν) :=
    funext fun ν ↦ map_add (Ds1L (aC s.fine) U) _ _
  rw [h, ← D0_eq_gradUT (aC s.fine) U fun z ↦ (f z).1]
  rfl

variable {s U}

/-- The tensor source at a bond with a unitary link, for data bounded at its two ends. -/
private theorem norm_sourceTensor_le
    {f : Fine[s.fine] → Mat × (Fin 4 → Fin 4 → Mat) × (Fin 4 → Mat)} {μ ν : Fin 4}
    {z : Fine[s.fine]} {M : ℝ} (hU : IsU (U μ z)) (h₀ : ‖f z‖ ≤ M)
    (h₁ : ‖f (z + unit _ μ)‖ ≤ M) : ‖s.sourceTensor U f μ ν z‖ ≤ 2 * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans h₀
  rw [two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · dsimp only
    split_ifs
    · rw [norm_neg, SupportCont.opNorm_Ad_unitary hU]
      exact (norm_fst_le _).trans h₁
    · rwa [norm_zero]
  · exact ((norm_le_pi_norm _ ν).trans (norm_le_pi_norm _ μ)).trans
      (((norm_fst_le _).trans (norm_snd_le _)).trans h₀)

/-- The tensor source at a site near the cut-off domain, where the links of a small field are
unitary. -/
private theorem norm_sourceTensor_le_of_near {G : GaugeGroup N} {j : ℕ} {c : ℝ}
    (hU : s.IsSmallNearCut G U j c)
    {f : Fine[s.fine] → Mat × (Fin 4 → Fin 4 → Mat) × (Fin 4 → Mat)} {x : Fine[S]}
    (hx : x ∈ nearD S s.dir) {z : Fine[s.fine]}
    (hz : dist (s.fine.ef z) (S.ef x) ≤ 6 * sp S.L S.k 0) {M : ℝ}
    (hf : ∀ v, dist (s.fine.ef v) (S.ef x) ≤ 7 * sp S.L S.k 0 → ‖f v‖ ≤ M) (μ ν : Fin 4) :
    ‖s.sourceTensor U f μ ν z‖ ≤ 2 * M := by
  have ha₀ : 0 < sp S.L S.k 0 := Lattices.sp_pos S.Lpos 0
  obtain ⟨Q, hs, hQ⟩ := hU.small
  obtain ⟨e, he, hxe⟩ := hx
  have hxe' : dist (S.ef x) (S.ef e) ≤ sp S.L S.k 0 := by simpa using dist_ef_le_of_dinf_le hxe
  have hsp {i : ℕ} : sp S.L S.k 0 ≤ sp S.L s.fine.k (i + 1) := by
    rw [← S.sp_shift 0]
    exact s.fine.sp_mono (by omega)
  have hz' : dist (s.fine.ef (z + unit _ μ)) (S.ef x) ≤ 7 * sp S.L S.k 0 := by
    have h₁ := dist_triangle (s.fine.ef (z + unit _ μ)) (s.fine.ef z) (S.ef x)
    have h₂ : dist (s.fine.ef (z + unit _ μ)) (s.fine.ef z) ≤ sp S.L s.fine.k 0 := by
      simpa using dist_ef_le_of_dinf_le (dinf_add_unit z μ)
    linarith [(s.fine.sp_mono (Nat.zero_le 1)).trans_eq (S.sp_shift 0)]
  have hmem {v : Fine[s.fine]} (hv : dist (s.fine.ef v) (S.ef x) ≤ 7 * sp S.L S.k 0) : v ∈ Q := by
    refine hQ _ he v ?_
    linarith [dist_triangle (s.fine.ef v) (S.ef x) (S.ef e), hsp (i := j)]
  have hz₇ : dist (s.fine.ef z) (S.ef x) ≤ 7 * sp S.L S.k 0 := by linarith
  exact norm_sourceTensor_le (G.unitary _ (hs.apply_mem_carrier (hmem hz₇) (hmem hz')))
    (hf z hz₇) (hf _ hz')

/-- The bounded source of data on one block, with the spacing of the block undone. -/
private theorem norm_sourceValue_le {w : detB s.fine.toDomSeq}
    {f : Fine[s.fine] → Mat × (Fin 4 → Fin 4 → Mat) × (Fin 4 → Mat)}
    (hf : Function.support f ⊆ s.fineSites w) {z : Fine[s.fine]} {M : ℝ} (hM : ‖f z‖ ≤ M)
    (ν : Fin 4) : ‖s.sourceValue f ν z‖ ≤ (s.formSpacing w)⁻¹ * M := by
  have hℓ : 0 < s.formSpacing w := SeqDom.sp_pos S.Lpos _
  have hM₀ := (norm_nonneg _).trans hM
  by_cases hz : f z = 0
  · simp only [sourceValue, hz, Prod.snd_zero, Pi.zero_apply, smul_zero, norm_zero]
    positivity
  have hs : ‖(sp S.L (S.k + 1) (s.fine.toDomSeq.sc z) : ℂ)‖ = s.formSpacing w := by
    rw [(sc_mem_blk s.fine.toDomSeq w.2 (hf hz)).1, Complex.norm_real]
    exact norm_of_nonneg hℓ.le
  rw [sourceValue, norm_smul, norm_inv, hs]
  exact mul_le_mul_of_nonneg_left
    (((norm_le_pi_norm _ ν).trans ((norm_snd_le _).trans (norm_snd_le _))).trans hM) (by positivity)

end Source

/-- **The transposed lift of the three sources** (Supplement `lem:form-lift`(ii), (iii), in the dual
form). Let the field of run B be small near the cut at a scale `j` at most one below the last layer,
and let the source `f` lie on one block `w` of run B. On the bonds of the cut-off domain the
transposed lift of `D_U s₂ + ∇ᵀ_U s₁ + s₀` is `∇ᵀ_Ũ t + q`. If `‖f‖ ≤ M` within `7a₀` of a site `x`,
with the spacing `a₀` of run A, then `‖t(x)‖ ≤ C M` and `‖q(x)‖ ≤ C ℓ_w⁻¹ M`. The threshold and `C`
depend on `N` and `L = 2h + 1` only. -/
theorem exists_firstLiftT_formSourceMap_eq [NeZero N] (h : ℕ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (S : SeqDom), hS S = h → ∀ (s : S.IsLocalShift) (G : GaugeGroup N) (j : ℕ)
      (U : Config N (SequenceAverages.N0 s.fine)), s.IsSmallNearCut G U j c →
      (∀ x, s.fine.toDomSeq.sc x ≤ j + 1) →
    ∀ (w : detB s.fine.toDomSeq) (f : Fine[s.fine] → Mat × (Fin 4 → Fin 4 → Mat) × (Fin 4 → Mat)),
      Function.support f ⊆ s.fineSites w →
    ∃ (t : Form2 N (SequenceAverages.N0 S)) (q : Form1 N (SequenceAverages.N0 S)),
      (∀ μ x, (μ, x) ∈ Form1.bondsIn (· ∈ s.dir) →
        s.firstLiftT U (s.formSourceMapₗ U f) μ x =
          ((gradUT (aC S) (firstAverage (fun _ ↦ True) logM U) t :
            Form1 N (SequenceAverages.N0 S)) + q) μ x) ∧
      ∀ x, ∀ M : ℝ, 0 ≤ M →
        (∀ z, dist (s.fine.ef z) (S.ef x) ≤ 7 * sp S.L S.k 0 → ‖f z‖ ≤ M) →
        (∀ μ ν, ‖t μ ν x‖ ≤ C * M) ∧ ∀ μ, ‖q μ x‖ ≤ C * (s.formSpacing w)⁻¹ * M := by
  obtain ⟨c₁, C₁, hc₁, hC₁, hgrad⟩ := exists_firstLiftT_gradUT_eq (N := N) h
  obtain ⟨c₂, C₂, hc₂, hC₂, hval⟩ := exists_norm_firstLiftT_le (N := N) h
  let L : ℝ := (2 * h + 1 : ℕ)
  have hL : 0 < L := by positivity
  refine ⟨min c₁ c₂, 2 * C₁ + 2 * C₁ * L + C₂, by positivity, by positivity, ?_⟩
  intro S hSh s G j U hU hsc w f hf
  have hSL : (S.L : ℝ) = L := by rw [L_eq S, hSh]
  have hℓw : 0 < s.formSpacing w := SeqDom.sp_pos S.Lpos _
  have hspw : (sp S.L s.fine.k j)⁻¹ ≤ L * (s.formSpacing w)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hℓw, inv_mul_le_iff₀ (Lattices.sp_pos S.Lpos j), mul_comm,
      ← hSL, ← SeqDom.sp_succ]
    exact s.fine.sp_mono (hsc w)
  obtain ⟨t, q, htq, hbd⟩ :=
    hgrad S hSh s G j U (hU.mono (min_le_left _ _)) (s.sourceTensor U f)
  let t' : Form2 N (SequenceAverages.N0 S) := fun μ ν ↦ (nearD S s.dir).indicator (t μ ν)
  let q' : Form1 N (SequenceAverages.N0 S) :=
    Form1.restrictOn (· ∈ s.dir) (q + s.firstLiftT U (s.sourceValue f))
  refine ⟨t', q', fun μ x hx ↦ ?_, fun x M hM hfM ↦ ?_⟩
  · have hcut : gradUT (aC S) (firstAverage (fun _ ↦ True) logM U) t' μ x =
        gradUT (aC S) (firstAverage (fun _ ↦ True) logM U) t μ x := by
      refine (gradUT_apply (n := SequenceAverages.N0 S) _ _ t' μ x).trans
        ((Finset.sum_congr rfl fun κ _ ↦ ?_).trans
          (gradUT_apply (n := SequenceAverages.N0 S) _ _ t μ x).symm)
      have h₁ : t' κ μ x = t κ μ x := Set.indicator_of_mem (mem_nearD_of_mem hx.1) _
      have h₂ : t' κ μ (x - unit _ κ) = t κ μ (x - unit _ κ) :=
        Set.indicator_of_mem (show x - unit _ κ ∈ nearD S s.dir from
          ⟨x, hx.1, dinf_sub_unit x κ⟩) _
      rw [h₁, h₂]
    have hsplit : s.firstLiftT U (s.formSourceMapₗ U f) =
        s.firstLiftT U (gradUT (aC s.fine) U (s.sourceTensor U f)) +
          s.firstLiftT U (s.sourceValue f) :=
      (congrArg (s.firstLiftT U) (s.formSourceMap_eq U f)).trans (map_add (s.firstLiftT U) _ _)
    have h₁ := (congrFun₂ htq μ x).trans (Form1.restrictOn_apply_of_mem _ hx)
    have h₂ : q' μ x = (q + s.firstLiftT U (s.sourceValue f)) μ x :=
      Form1.restrictOn_apply_of_mem _ hx
    exact (congrFun₂ hsplit μ x).trans ((congrArg (· + _) h₁).trans
      ((add_assoc _ _ _).trans (congrArg₂ (· + ·) hcut.symm h₂.symm)))
  have hi : 0 ≤ (s.formSpacing w)⁻¹ := by positivity
  have hnear (hx : x ∈ nearD S s.dir) := hbd x (2 * M) (by positivity)
    fun μ ν z hz ↦ norm_sourceTensor_le_of_near hU hx hz hfM μ ν
  refine ⟨fun μ ν ↦ ?_, fun μ ↦ ?_⟩
  · by_cases hx : x ∈ nearD S s.dir
    · rw [show t' μ ν x = t μ ν x from Set.indicator_of_mem hx _]
      refine ((hnear hx).1 μ ν).trans ?_
      have : 0 ≤ (2 * C₁ * L + C₂) * M := by positivity
      linarith
    · rw [show t' μ ν x = 0 from Set.indicator_of_notMem hx _, norm_zero]
      positivity
  by_cases hx : (μ, x) ∈ Form1.bondsIn (· ∈ s.dir)
  swap
  · rw [show q' μ x = 0 from Form1.restrictOn_apply_of_notMem _ hx, norm_zero]
    positivity
  rw [show q' μ x = (q + s.firstLiftT U (s.sourceValue f)) μ x from
    Form1.restrictOn_apply_of_mem _ hx]
  have h₁ := (hnear (mem_nearD_of_mem hx.1)).2 μ
  have h₂ := hval S hSh s G j U (hU.mono (min_le_right _ _)) (s.sourceValue f) x
    ((s.formSpacing w)⁻¹ * M) (by positivity) (fun ν z hz ↦ norm_sourceValue_le hf (hfM z (hz.trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Lattices.sp_pos S.Lpos 0).le))) ν) μ
  calc _ ≤ C₁ * (sp S.L s.fine.k j)⁻¹ * (2 * M) + C₂ * ((s.formSpacing w)⁻¹ * M) :=
        (norm_add_le _ _).trans (add_le_add h₁ h₂)
    _ ≤ C₁ * (L * (s.formSpacing w)⁻¹) * (2 * M) + C₂ * ((s.formSpacing w)⁻¹ * M) := by gcongr
    _ = (2 * C₁ * L + C₂) * (s.formSpacing w)⁻¹ * M := by ring
    _ ≤ _ := by
        gcongr
        linarith

/-- **The lifted row of run A's one-form propagator**, the field `lift_bound` of
`HasFormGalerkinEstimates`. The bounds of run A are assumed here (expected from Core
`thm:propagators`(i), (viii) on the local cubes). The field of run B is small near the cut at a
scale `j` at most one below the last layer. The threshold `c` and the constant `C₀` depend on `N`
and `L = 2h + 1` only. Supplement `lem:form-lift`(iii), `prop:form-galerkin`,
[WL] `eq:lift-tails`. -/
theorem exists_formLift_bound [NeZero N] (h : ℕ) : ∃ c C₀ : ℝ, 0 < c ∧ 0 < C₀ ∧
    ∀ (S : SeqDom), hS S = h → ∀ (s : S.IsLocalShift) (G : GaugeGroup N) (hG : G.LieInput) (j : ℕ)
      (U : Config N (SequenceAverages.N0 s.fine)), s.IsSmallNearCut G U j c →
      (∀ x, s.fine.toDomSeq.sc x ≤ j + 1) →
      ∀ r C δ : ℝ, 0 ≤ C → δ ∈ Set.Icc (0 : ℝ) 1 → δ ≤ r →
      HasFormRunBounds S hG (firstAverage (fun _ ↦ True) logM U) s.dir r C →
      HasBlockKernelBound s.sharedSites s.fineSites
        (fun f ↦ Function.swap (GsD S hG (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U) 1
          s.dir (aC_ne S) (s.firstLiftT U (s.formSourceMapₗ U f))))
        (fun y w ↦ C₀ * C * ∑ v, exp (-(δ * s.formDist v w)) *
          ((s.formSpacing y + s.formSpacing y ^ 2 / s.formSpacing w) *
            exp (-(δ * s.formDist y v)))) := by
  obtain ⟨c, K, hc, hK, hsource⟩ := exists_firstLiftT_formSourceMap_eq (N := N) h
  refine ⟨c, K * exp 32, hc, by positivity, ?_⟩
  intro S hSh s G hG j U hU hsc r C δ hC hδ hr hrun y w x hx f hf M hM hfM
  have hℓ (v) : 0 < s.formSpacing v := SeqDom.sp_pos S.Lpos _
  have hℓw := hℓ w
  have hℓy := hℓ y
  obtain ⟨t, q, htq, hbd⟩ := hsource S hSh s G j U hU hsc w f hf
  -- the data near a block of run A
  let m (p : detB S.toDomSeq) : ℝ :=
    exp 32 * exp (-(δ * S.toContSeq.dd (S.ef p) (s.fine.ef w))) * M
  have hm (p) : 0 ≤ m p := by positivity
  have hnear (p : detB S.toDomSeq) (x) (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc p) p) :=
    hbd x (m p) (hm p) fun z hd ↦ by
      by_cases hz : f z = 0
      · rw [hz, norm_zero]
        exact hm p
      refine (hfM z (hf hz)).trans (le_mul_of_one_le_left hM ?_)
      rw [← exp_add]
      refine one_le_exp ?_
      have h₁ := s.dd_le_of_dist_le p.2 hx (hf hz) hd
      have h₂ := mul_le_mul hδ.2 h₁ (S.toContSeq.dd_nonneg _ _) zero_le_one
      linarith
  -- the sum over the blocks of run A
  obtain ⟨y', hy', hyy, hxy⟩ := hx
  have hspy := s.isBlockIndex_coarse.spacing (i := y) ⟨hy', hyy⟩
  let A := C * (K * s.formSpacing y + K * (s.formSpacing w)⁻¹ * s.formSpacing y ^ 2) * exp 32 * M
  have hA : 0 ≤ A := by positivity
  let F (z : Tor (ellT S.L S.mT)) : ℝ := A * (exp (-(δ * S.toContSeq.dd z (s.fine.ef w))) *
    exp (-(δ * S.toContSeq.dd (s.fine.ef y) z)))
  have hsum (μ) : ‖GsD S hG (fun _ ↦ True) logM (firstAverage (fun _ ↦ True) logM U) 1 s.dir
      (aC_ne S) (s.firstLiftT U (s.formSourceMapₗ U f)) μ x‖ ≤
        ∑ v : detB s.fine.toDomSeq, F (s.fine.ef v) := by
    rw [GsD_congr_restrictOn hG _ _ htq]
    refine (hrun.norm_GsD_gradUT_add_le hK.le (by positivity) hm (fun p x hx ↦ (hnear p x hx).1)
      (fun p x hx ↦ (hnear p x hx).2) (BD_sub S s.dir hy') hxy μ).trans
      (le_trans (Finset.sum_le_sum fun p _ ↦ ?_)
        (s.sum_detB_le_sum_fine (F := F) fun z ↦ by positivity))
    have hd : S.dF y' p = S.toContSeq.dd (s.fine.ef y) (S.ef p) := by rw [← hyy]; rfl
    have hd₀ := S.toContSeq.dd_nonneg (s.fine.ef y) (S.ef p)
    rw [← hspy, hd]
    calc _ ≤ C * exp (-(δ * S.toContSeq.dd (s.fine.ef y) (S.ef p))) *
          (K * s.formSpacing y + K * (s.formSpacing w)⁻¹ * s.formSpacing y ^ 2) * m p := by
          have := hm p
          gcongr
      _ = F (S.ef p) := by simp only [F, A, m]; ring
  have htot : 0 ≤ ∑ v : detB s.fine.toDomSeq, F (s.fine.ef v) :=
    Finset.sum_nonneg fun v _ ↦ by positivity
  refine ((pi_norm_le_iff_of_nonneg htot).2 hsum).trans ?_
  dsimp only
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  simp only [F, A, formDist]
  exact le_of_eq (by ring)

end Lattices.SeqDom.IsLocalShift

end CoreLean
