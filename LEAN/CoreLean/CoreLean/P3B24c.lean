module

public import CoreLean.P3B24b
public import CoreLean.RetainedAdmissibleBlockChart
public import CoreLean.RetainedBlockAverageLocality

@[expose] public section

/-! # `lem:layer-pair`(i), P3B24c: the bound of `W(y, x)` on a support

For the moved configuration `𝐔 = e^{ia₀A'}U` on a support `W` with the collar, at every fine site `x`, with `y` the
point of its determining block (layer `n`): the chain transport `W(y, x) = blockChainTransport` is the composite
transport of the levels (P3B24a, `WB_zero_add`), which reads `𝐔` only on the bonds of the block `Δ(y)`
(`retainedAverageTransport_congr_on_block`); there the move equals its cut-off to `W ∩ Ω_{n-1}`, and
`levels_transports_bound` gives `‖Ad_{W(y,x)}^{±1}Z‖ ≤ 2‖Z‖`.
* `chainSite_mem_block`, `chainSite_top`, `block_mem_domain`, `supported_W_bound`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  RetainedGauge RetainedInteriorStraddling RelativeAverage AxialReference LatticePaths
  RegularAverages BlockPaths LatticeKappa RetainedInteriorParentChain Metric
  RetainedStraddlingRegularity RetainedRegionalRegularAverages RetainedAxialSmallness WalkLocal
  AxialStraightLattice BoxGeometry RetainedCloseTransports LevelsBridge AverageHolo PairConcrete
  RetainedSmallField BlockFormDirichlet RetainedChainTransport
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Level[" S ", " j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)

/-- The chain of a site of a determining block stays in the block. -/
theorem chainSite_mem_block (S : SeqDom) (p : BPt S) (m : ℕ) (x : Level[S, m])
    (hx : levelPoint S m x ∈ S.Δy p.val) :
    ∀ r, m + r ≤ p.val.1 → levelPoint S (m + r) (chainSite S m x r) ∈ S.Δy p.val := by
  intro r
  induction r with
  | zero => intro _; exact hx
  | succ r ih =>
    intro hr
    exact parent_mem_determining_block S p (show m + r < p.val.1 by omega) (chainSite S m x r) (ih (by omega))

/-- A site of the top level of a determining block is its point, in the coordinates of `baseOf`. -/
theorem chainSite_top (S : SeqDom) (p : BPt S) :
    ∀ j (hj : j = p.val.1) (y : Level[S, j]), levelPoint S j y ∈ S.Δy p.val →
      y = baseOf (hS S) S.mT S.k (fun σ => ((crd S p.val.1 p.val.2) σ).val) j j := by
  intro j hj y hy
  subst hj
  rw [at_top_eq_centre S p y hy]
  funext σ
  simp [baseOf]

/-- The sites of the determining block of a point of the layer `d + 1` lie in `Ω_d`, and in a support with the
collar. -/
theorem block_mem_domain (T : SeqDom) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM) {W : Set Fine[T]}
    (hW : SupportCollar T W) (p : BPt T) {d : ℕ} (hd : p.val.1 = d + 1) (z : Fine[T])
    (hz : T.ef z ∈ T.Δy p.val) : z ∈ T.ef ⁻¹' T.Ω d ∩ W := by
  obtain ⟨⟨j, y⟩, hjk, hyΓ⟩ := p
  change j = d + 1 at hd
  subst hd
  change T.ef z ∈ T.Δy (d + 1, y) at hz
  have hdist := T.mem_Δ_dist hz
  have hy : y ∈ T.Ω (d + 1) := hyΓ.1.1
  have hsp : sp T.L T.k (d + 1) = T.L * sp T.L T.k d := by simp only [Lattices.sp, pow_succ]; ring
  have hspd := Lattices.sp_pos (k := T.k) T.Lpos d
  have hRMr : (2 : ℝ) * T.L ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  have hzΩ : T.ef z ∈ T.Ω d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hd
    · rw [hd0, T.Ω_zero]; trivial
    · by_contra hzn
      have hk : d < T.k := by omega
      have hsep := T.sep d hd hk ⟨_, hzn⟩ ⟨_, hy⟩
      have h2 := setDist_le (show T.ef z ∈ (T.Ω d)ᶜ from hzn) hy
      rw [hsp] at hdist
      nlinarith
  refine ⟨hzΩ, ?_⟩
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    refine hW z y hy (hdist.trans ?_)
    have := Lattices.sp_pos (k := T.k) T.Lpos 1
    linarith
  · refine hW z (T.ef z) (T.Ω_anti (by omega) hzΩ) ?_
    rw [dist_self]
    exact mul_nonneg (by norm_num) (Lattices.sp_pos T.Lpos _).le

/-- `W(y, x)` is the composite transport of the block of `x`. -/
theorem blockChainTransport_eq [NeZero N] (T : SeqDom) (V : Cfg[T]) (x : Fine[T]) :
    let p := determiningBlockOfFine T x
    blockChainTransport T V x = retainedAverageTransport (hS T) T.mT T.k p.val.1
      (fun σ => ((crd T p.val.1 p.val.2) σ).val) V
      (chainPts T 0 x p.val.1 (by rw [Nat.zero_add]; exact p.property.1)) := by
  intro p
  set n := p.val.1 with hn
  let c : Fin 4 → ℤ := fun σ => ((crd T p.val.1 p.val.2) σ).val
  have hn' : 0 + n ≤ T.k := by rw [Nat.zero_add]; exact p.property.1
  have hx0 : levelPoint T 0 x ∈ T.Δy p.val := mem_determiningBlockOfFine T x
  have hc : baseOf (hS T) T.mT T.k c (0 + n) (0 + n) = chainSite T 0 x n :=
    (chainSite_top T p (0 + n) (by omega) (chainSite T 0 x n)
      (chainSite_mem_block T p 0 x hx0 n (by omega))).symm
  have hbr := chainTransport_eq_WB T V 0 x n hn' c hc
  have hz := WB_zero_add (hS T) (nn (hS T) T.mT T.k) (baseOf (hS T) T.mT T.k c (0 + n))
    (fun l => averaged T V l) n 0 (chainPts T 0 x n hn')
  change chainTransport T .mean V 0 x n hn' = _
  rw [hbr]
  refine hz.trans ?_
  unfold retainedAverageTransport
  have e : baseOf (hS T) T.mT T.k c (0 + n) = baseOf (hS T) T.mT T.k c n := by rw [Nat.zero_add]
  rw [e]
  rfl

end

end CoreLean.RetainedVariational
