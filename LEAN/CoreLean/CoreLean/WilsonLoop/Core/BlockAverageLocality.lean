module

public import CoreLean.WilsonLoop.Proof.IteratedAverage
public import CoreLean.WilsonLoop.Lattice.GFieldCast
public import CoreLean.WilsonLoop.Lattice.ConfigHol
public import CoreLean.WilsonLoop.Core.Grid
public import CoreLean.WilsonLoop.Core.BondLoops
public import CoreLean.StraightExtension

/-!
# The domain of the block average and its locality

The average of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`)
is `M(U)(c) = e^{iβ_c(U)} U([c])` on the set `𝒪_c` of the fields whose loops `ℓ_c(x, Γ, Γ')`
satisfy `‖U(ℓ) - 1‖ ≤ r_G`, and `M(U)(c) = U([c])` otherwise; `M^n` is its `n`-fold iterate.
It is not continuous: it jumps where a loop leaves the ball of radius `r_G`.  This file proves
that it is continuous on the closed set on which it takes the first branch, and that it is
local: by `def:block-paths`, the paths of a bond `c` run in the two blocks `B(c₋) ∪ B(c₊)`, so
`M(U)(c)` reads `U` only on the bonds of these blocks.

The average is `CoreLean.WilsonLoop.blockAverage` (`Proof/BlockAverage.lean`) and its iterate
`CoreLean.WilsonLoop.averagePow` (`Proof/IteratedAverage.lean`).  Upstream's
`CoreLean.StraightExtension.average_locality` (`CoreLean/AverageLocality.lean`) is the same
locality in the form of an equality (two configurations which agree on the bonds of the two
blocks have the same average) for the chart average, `CoreLean.AverageHolo.avgG_congr`
(`Core/LocalAverages.lean`) for the average with any domain and logarithm, and
`CoreLean.RelativeAverage.retainedAverageTransport_congr_on_block`
(`CoreLean/RetainedBlockAverageLocality.lean`) is a counterpart for upstream's retained
averages.  Besides the equality, the locality is stated here as a continuity statement, which
is what the closedness of the constraint sets of the variational problem needs
(`Core/FieldAverageDomain.lean`, `Core/MinimiserExistence.lean`).

## Main definitions

* `CoreLean.Config.AvgLoopsAt`, `CoreLean.Config.AvgLoopsIn`,
  `CoreLean.WilsonLoop.avgDomain`: `𝒪_c` for one bond, `⋂_c 𝒪_c` for one step, and the global
  set for `k` steps.
* `CoreLean.Config.AvgLoopsLtAt`: the strict condition `‖U(ℓ) - 1‖ < r` at the loops of a bond,
  which defines an open subset of `𝒪_c`.
* `CoreLean.WilsonLoop.blockPair`: the sites of the two blocks `B(c₋) ∪ B(c₊)` of a bond.

## Main statements

* `CoreLean.WilsonLoop.continuousOn_blockAverage`,
  `CoreLean.WilsonLoop.isClosed_avgDomain_and_continuousOn`: the average and its iterate are
  continuous on the closed sets on which every step takes the first branch.
* `CoreLean.Config.eventually_avgLoopsLtAt`: the strict condition is open along continuous
  families of configurations.
* `CoreLean.Config.avgLoopsAt_iff_loopsIn`, `CoreLean.Config.avgLoopsLtAt_iff_loopsIn`: for odd
  `L` the two conditions are `RelativeAverage.LoopsIn` (`Core/BondLoops.lean`) for the closed and
  the open ball, at the centre `L y` with `L / 2` points on each side.
* `CoreLean.WilsonLoop.blockPair_scaleSite`, `CoreLean.WilsonLoop.blockPair_ofs_single`: the
  centres of the two blocks of a bond lie in them.
* `CoreLean.WilsonLoop.blockPair_of_mem_blockPaths`,
  `CoreLean.WilsonLoop.blockPair_of_mem_lpathZ`: the paths and the loops of a bond run in its two
  blocks; `CoreLean.WilsonLoop.length_lpathZ_le`: the loops have at most `6L` bonds.
* `CoreLean.WilsonLoop.continuousOn_hol_lpathZ`, `CoreLean.WilsonLoop.isClosed_inter_avgLoopsAt`,
  `CoreLean.WilsonLoop.continuousOn_blockAverage_apply`: the locality of the loops and of the
  average at a bond.
* `CoreLean.WilsonLoop.blockIdx_of_blockPair`: a site of the two blocks of a bond lies in the
  block of one of its ends.
* `CoreLean.Config.avgLoopsAt_cast_iff`, `CoreLean.WilsonLoop.blockPair_cast_iff`: `𝒪_c` and the
  blocks of a bond are invariant under the transport along equalities of sizes.

## Implementation notes

`CoreLean.WilsonLoop.blockIdx_of_bm`, `CoreLean.WilsonLoop.blockIdx_of_bp` and
`CoreLean.WilsonLoop.blockIdx_of_blockPair` locate the sites of the two blocks of a bond in the
blocks of its ends; they are here rather than in `Core/Grid.lean` because they read the blocks
`Bm`, `Bp` of upstream's `CoreLean.AxialReference` and `scaleSite`, which `Core/Grid.lean` does
not import.

The global set `CoreLean.WilsonLoop.avgDomain` (the first branch at every bond of every step) is
kept for the iterated average itself; the variational problem on a support uses the smaller
domains of `Core/FieldAverageDomain.lean`, which ask the first branch only at the bonds the
constraints read.

## References

* Core, `def:average`, `eq:average`, `def:block-paths`, `lem:average`(ii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The domain of the average -/

section AvgDomain

open AverageHolo BlockPaths

variable {n : ℕ}

/-- The loops `ℓ_c(x, Γ, Γ')` of every bond `c` of the coarse lattice lie in the ball of radius
`r` about `1` in the operator norm: the configuration lies in `⋂_c 𝒪_c` (Core, `def:average`),
for the paths of `CoreLean.Config.blockAverage`. -/
def _root_.CoreLean.Config.AvgLoopsIn (r : ℝ) (L : ℕ) (U : Config N (L * n)) : Prop :=
  ∀ (μ : Fin 4) (y : Site n) (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)),
    Average.InBall r (U.hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ'))

theorem isClosed_avgLoopsIn {G : GaugeGroup N} (r : ℝ) (L : ℕ) :
    IsClosed {V : GField G (L * n) | V.toConfig.AvgLoopsIn r L} := by
  simp only [Config.AvgLoopsIn, Set.ofPred_forall]
  refine isClosed_iInter fun μ ↦ isClosed_iInter fun y ↦ isClosed_iInter fun x ↦
    isClosed_iInter fun Γ ↦ isClosed_iInter fun Γ' ↦ isClosed_le ?_ continuous_const
  exact ((Units.continuous_val.comp (continuous_subtype_val.comp
    (GField.continuous_hol (G := G) _))).sub continuous_const).norm

namespace Average

open CoreLean.Average

variable {ι : Type*} [Fintype ι] {P P' : ι → Type*} [∀ x, Fintype (P x)] [∀ x, Fintype (P' x)]

/-- The average with the logarithm on the ball of radius `r < 1` depends continuously on a
parameter on a set on which the transports depend continuously on it and every loop lies in the
ball. -/
theorem continuousOn_avg_inBall_of_continuousOn {α : Type*} [TopologicalSpace α] {r : ℝ}
    (hr : r < 1) {s : Set α} {g : α → ∀ x, P x → GLN} {h : α → ι → GLN}
    {g' : α → ∀ x, P' x → GLN} {k : α → GLN} (hg : ∀ x Γ, ContinuousOn (fun a ↦ g a x Γ) s)
    (hh : ∀ x, ContinuousOn (fun a ↦ h a x) s) (hg' : ∀ x Γ', ContinuousOn (fun a ↦ g' a x Γ') s)
    (hk : ContinuousOn k s)
    (hs : ∀ a ∈ s, ∀ x Γ Γ', InBall r (loop (g a) (h a) (g' a) (k a) x Γ Γ')) :
    ContinuousOn (fun a ↦ avg (InBall r) logU (g a) (h a) (g' a) (k a)) s := by
  have hl : ∀ x Γ Γ', ContinuousOn
      (fun a ↦ ((loop (g a) (h a) (g' a) (k a) x Γ Γ' : GLN) : Mat)) s :=
    fun x Γ Γ' ↦ Units.continuous_val.comp_continuousOn
      ((((hg x Γ).mul (hh x)).mul (hg' x Γ').inv).mul hk.inv)
  have hlog : ∀ x Γ Γ', ContinuousOn
      (fun a ↦ LogM ((loop (g a) (h a) (g' a) (k a) x Γ Γ' : GLN) : Mat)) s :=
    fun x Γ Γ' ↦ (continuousOn_LogM hr).comp (hl x Γ Γ') fun a ha ↦ hs a ha x Γ Γ'
  have hβ : ContinuousOn (fun a ↦ beta logU (g a) (h a) (g' a) (k a)) s := by
    refine continuousOn_finsetSum _ fun x _ ↦ continuousOn_finsetSum _ fun Γ _ ↦
      continuousOn_finsetSum _ fun Γ' _ ↦ ?_
    exact ((hlog x Γ Γ').const_smul (1 / Complex.I : ℂ)).const_smul (wt P P' x)
  have hf : ContinuousOn (fun a ↦ expU (Complex.I • beta logU (g a) (h a) (g' a) (k a)) * k a)
      s :=
    (continuous_expU.comp_continuousOn (hβ.const_smul Complex.I)).mul hk
  refine hf.congr fun a ha ↦ ?_
  simp only [avg]
  split_ifs with h'
  · rfl
  · exact absurd (hs a ha) h'

/-- The average with the logarithm on the ball of radius `r < 1` depends continuously on
transports which depend continuously on a parameter, on the set of the parameters at which every
loop lies in the ball. -/
theorem continuousOn_avg_inBall {α : Type*} [TopologicalSpace α] {r : ℝ} (hr : r < 1)
    {g : α → ∀ x, P x → GLN} {h : α → ι → GLN} {g' : α → ∀ x, P' x → GLN} {k : α → GLN}
    (hg : ∀ x Γ, Continuous fun a ↦ g a x Γ) (hh : ∀ x, Continuous fun a ↦ h a x)
    (hg' : ∀ x Γ', Continuous fun a ↦ g' a x Γ') (hk : Continuous k) :
    ContinuousOn (fun a ↦ avg (InBall r) logU (g a) (h a) (g' a) (k a))
      {a | ∀ x Γ Γ', InBall r (loop (g a) (h a) (g' a) (k a) x Γ Γ')} :=
  continuousOn_avg_inBall_of_continuousOn hr (fun x Γ ↦ (hg x Γ).continuousOn)
    (fun x ↦ (hh x).continuousOn) (fun x Γ' ↦ (hg' x Γ').continuousOn) hk.continuousOn
    fun _ ha ↦ ha

end Average

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)

/-- The average is continuous on the closed set `⋂_c 𝒪_c` (Core, `def:average`: "the second line
of `eq:average` … plays no role in any estimate"). -/
theorem continuousOn_blockAverage [NeZero (L * n)] :
    ContinuousOn (blockAverage G hr L : GField G (L * n) → GField G n)
      {V | V.toConfig.AvgLoopsIn r L} := by
  refine continuousOn_pi.2 fun μ ↦ continuousOn_pi.2 fun y ↦ ?_
  refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
  have hc : ∀ γ : List (Bond (L * n)), Continuous fun V : GField G (L * n) ↦ V.toConfig.hol γ :=
    fun γ ↦ continuous_subtype_val.comp (GField.continuous_hol γ)
  refine (Average.continuousOn_avg_inBall hr.lt_one (fun _ _ ↦ hc _) (fun _ ↦ hc _)
    (fun _ _ ↦ hc _) (hc _)).mono fun V hV x Γ Γ' ↦ ?_
  rw [loop_eq_holZ]
  exact hV μ y x Γ Γ'

variable [NeZero L]

/-- The closed set `𝒪` of the fields of the lattice `k` steps finer at which every average of the
iteration `M^k` takes the first branch of `eq:average`, at every bond. -/
def avgDomain {n : ℕ} [NeZero n] : (k : ℕ) → Set (GField G (fineSize L n k))
  | 0 => Set.univ
  | k + 1 => {V | V.toConfig.AvgLoopsIn r L ∧ blockAverage G hr L V ∈ avgDomain k}

variable {n : ℕ} [NeZero n]

/-- `𝒪` is closed, and `M^k` is continuous on it. -/
theorem isClosed_avgDomain_and_continuousOn (k : ℕ) :
    IsClosed (avgDomain hr L (n := n) k) ∧
      ContinuousOn (averagePow G hr L (n := n) k) (avgDomain hr L k) := by
  induction k with
  | zero => exact ⟨isClosed_univ, continuous_id.continuousOn⟩
  | succ k ih =>
    have hA := isClosed_avgLoopsIn (G := G) (n := fineSize L n k) r L
    have hB := continuousOn_blockAverage hr L (n := fineSize L n k)
    have he : avgDomain hr L (n := n) (k + 1) =
        {V | V.toConfig.AvgLoopsIn r L} ∩ blockAverage G hr L ⁻¹' avgDomain hr L k := rfl
    refine ⟨he ▸ hB.preimage_isClosed_of_isClosed hA ih.1, ?_⟩
    rw [he]
    exact ih.2.comp (hB.mono Set.inter_subset_left) fun V hV ↦ hV.2

theorem isClosed_avgDomain (k : ℕ) : IsClosed (avgDomain hr L (n := n) k) :=
  (isClosed_avgDomain_and_continuousOn hr L k).1

theorem continuousOn_averagePow (k : ℕ) :
    ContinuousOn (averagePow G hr L (n := n) k) (avgDomain hr L k) :=
  (isClosed_avgDomain_and_continuousOn hr L k).2

end AvgDomain

/-! ### Locality of the average -/

section Locality

open AverageHolo BlockPaths LatticePaths AxialReference

variable {G : GaugeGroup N} {n : ℕ}

/-- The loops `ℓ_c(x, Γ, Γ')` of the bond `c` of the coarse lattice from `y` in the direction
`μ` lie in the ball of radius `r` about `1`: the configuration lies in `𝒪_c` (Core,
`def:average`). -/
def _root_.CoreLean.Config.AvgLoopsAt (r : ℝ) (L : ℕ) (U : Config N (L * n)) (μ : Fin 4)
    (y : Site n) : Prop :=
  ∀ (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)),
    Average.InBall r (U.hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ'))

theorem _root_.CoreLean.Config.avgLoopsIn_iff_forall_avgLoopsAt {r : ℝ} {L : ℕ}
    {U : Config N (L * n)} : U.AvgLoopsIn r L ↔ ∀ μ y, U.AvgLoopsAt r L μ y :=
  Iff.rfl

/-- The fine sites of the two blocks `B(c₋) ∪ B(c₊)` of the bond `c` of the coarse lattice from
`y` in the direction `μ` (Core, `def:average`, `def:block-paths`). -/
def blockPair (L : ℕ) [NeZero (L * n)] (μ : Fin 4) (y : Site n) (w : Site (L * n)) : Prop :=
  Bm (scaleSite L y) (L / 2) w ∨ Bp (scaleSite L y) (L / 2) μ w

/-- The loops of a bond lie in the ball for a configuration if and only if they do for the
configuration transported along equalities of sizes, at the transported bond. -/
theorem _root_.CoreLean.Config.avgLoopsAt_cast_iff {r : ℝ} {L L' n' : ℕ} (hL : L = L')
    (hn : n = n') (e : L * n = L' * n') (U : Config N (L * n)) (μ : Fin 4) (y : Site n) :
    (U.cast e).AvgLoopsAt r L' μ (y.cast hn) ↔ U.AvgLoopsAt r L μ y := by
  subst hL hn
  rfl

/-- The loops `ℓ_c(x, Γ, Γ')` of the bond `c` of the coarse lattice from `y` in the direction `μ`
lie in the open ball of radius `r` about `1` in the operator norm: the strict condition, which
defines an open subset of `𝒪_c` (Core, `def:average`; `Config.AvgLoopsAt` is the condition of
`𝒪_c`).  Equalities of germs at a configuration, which derivatives need, hold on it
(`Config.eventually_avgLoopsLtAt`). -/
def _root_.CoreLean.Config.AvgLoopsLtAt (r : ℝ) (L : ℕ) (U : Config N (L * n)) (μ : Fin 4)
    (y : Site n) : Prop :=
  ∀ (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)),
    ‖((U.hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ') : GLN) :
      Mat) - 1‖ < r

section AvgLoopsLtAt

variable {r r' : ℝ} {L : ℕ} {μ : Fin 4} {y : Site n} {U : Config N (L * n)}

/-- The strict condition implies the condition of `𝒪_c`. -/
theorem _root_.CoreLean.Config.AvgLoopsLtAt.avgLoopsAt (h : U.AvgLoopsLtAt r L μ y) :
    U.AvgLoopsAt r L μ y :=
  fun x Γ Γ' ↦ (h x Γ Γ').le

/-- The strict condition is monotone in the radius. -/
theorem _root_.CoreLean.Config.AvgLoopsLtAt.mono (h : U.AvgLoopsLtAt r L μ y) (hr : r ≤ r') :
    U.AvgLoopsLtAt r' L μ y :=
  fun x Γ Γ' ↦ (h x Γ Γ').trans_le hr

/-- The condition of `𝒪_c` for a radius implies the strict condition for every larger radius. -/
theorem _root_.CoreLean.Config.AvgLoopsAt.avgLoopsLtAt (h : U.AvgLoopsAt r L μ y) (hr : r < r') :
    U.AvgLoopsLtAt r' L μ y :=
  fun x Γ Γ' ↦ (h x Γ Γ').trans_lt hr

/-- The loops of the trivial configuration are trivial: it satisfies the strict condition for
every positive radius. -/
theorem _root_.CoreLean.Config.avgLoopsLtAt_one (hr : 0 < r) :
    (1 : Config N (L * n)).AvgLoopsLtAt r L μ y :=
  fun x Γ Γ' ↦ by simpa only [Config.hol_one, Units.val_one, sub_self, norm_zero] using hr

/-- **The strict condition is open**: along a family of configurations whose values on the
positive bonds are continuous at `p₀`, the loops of a bond stay in the open ball near `p₀`. -/
theorem _root_.CoreLean.Config.eventually_avgLoopsLtAt {X : Type*} [TopologicalSpace X]
    {U : X → Config N (L * n)} {p₀ : X}
    (hU : ∀ σ w, ContinuousAt (fun p ↦ ((U p σ w : GLN) : Mat)) p₀)
    (h : (U p₀).AvgLoopsLtAt r L μ y) : ∀ᶠ p in nhds p₀, (U p).AvgLoopsLtAt r L μ y := by
  refine Filter.eventually_all.2 fun x ↦ Filter.eventually_all.2 fun Γ ↦
    Filter.eventually_all.2 fun Γ' ↦ ?_
  exact ((Config.continuousAt_hol hU _).sub continuousAt_const).norm.eventually_lt
    continuousAt_const (h x Γ Γ')

/-! #### The two conditions as loops of a bond in a set -/

/-- For odd `L = 2h + 1` the loops `ℓ_c(x, Γ, Γ')` of the bond `c` from `L y` in the direction `μ`,
read with the length `L` of the coarse bond, are the loops of upstream's relative averages, read
with `h = L / 2` points on each side of the centre: their holonomies lie in a set `inN` if and only
if `RelativeAverage.LoopsIn inN` holds at `L y`. -/
theorem _root_.CoreLean.Config.forall_hol_lpathZ_iff_loopsIn (hL : Odd L) (inN : GLN → Prop) :
    (∀ (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)),
      inN (U.hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ'))) ↔
      RelativeAverage.LoopsIn inN U (scaleSite L y) μ (L / 2) := by
  have e : ((L : ℕ) : ℤ) = ((2 * (L / 2) + 1 : ℕ) : ℤ) := by
    rw [Nat.two_mul_div_two_add_one_of_odd hL]
  rw [e]
  rfl

/-- **`𝒪_c` is the set of the configurations whose loops lie in the ball** (Core, `def:average`):
for odd `L`, the condition `AvgLoopsAt` of the Core's average at the bond from `L y` is
`RelativeAverage.LoopsIn (Average.InBall r)` at `L y`, with `L / 2` points on each side of the
centre of a block. -/
theorem _root_.CoreLean.Config.avgLoopsAt_iff_loopsIn (hL : Odd L) :
    U.AvgLoopsAt r L μ y ↔
      RelativeAverage.LoopsIn (Average.InBall r) U (scaleSite L y) μ (L / 2) :=
  Config.forall_hol_lpathZ_iff_loopsIn hL _

/-- For odd `L`, the strict condition `AvgLoopsLtAt` at the bond from `L y` is
`RelativeAverage.LoopsIn` for the open ball `‖W - 1‖ < r` at `L y`. -/
theorem _root_.CoreLean.Config.avgLoopsLtAt_iff_loopsIn (hL : Odd L) :
    U.AvgLoopsLtAt r L μ y ↔
      RelativeAverage.LoopsIn (fun W ↦ ‖(W : Mat) - 1‖ < r) U (scaleSite L y) μ (L / 2) :=
  Config.forall_hol_lpathZ_iff_loopsIn (U := U) (y := y) (μ := μ) hL fun W ↦ ‖(W : Mat) - 1‖ < r

end AvgLoopsLtAt

/-- The blocks of a bond are invariant under the transport along equalities of sizes. -/
theorem blockPair_cast_iff {L L' n' : ℕ} [NeZero (L * n)] [NeZero (L' * n')] (hL : L = L')
    (hn : n = n') (e : L * n = L' * n') {μ : Fin 4} {y : Site n} {w : Site (L * n)} :
    blockPair L' μ (y.cast hn) (w.cast e) ↔ blockPair L μ y w := by
  subst hL hn
  rfl

/-- The transport along a path depends continuously on a parameter if the values of the field on
the bonds of the path do. -/
theorem continuousOn_hol_of_forall {X : Type*} [TopologicalSpace X] {m : ℕ} [NeZero m]
    {f : X → GField G m} {s : Set X} {P : Site m → Prop}
    (hf : ∀ σ w, P w → P (w + unit m σ) → ContinuousOn (fun a ↦ f a σ w) s) :
    ∀ γ : List (Bond m), (∀ t ∈ γ, P t.site ∧ P t.plus) →
      ContinuousOn (fun a ↦ (f a).toConfig.hol γ) s
  | [], _ => continuousOn_const
  | t :: γ, hγ => by
    simp only [LatticePaths.hol_cons]
    refine ContinuousOn.mul ?_ (continuousOn_hol_of_forall hf γ fun t' ht' ↦
      hγ t' (List.mem_cons_of_mem _ ht'))
    obtain ⟨hs, hp⟩ := hγ t List.mem_cons_self
    obtain ⟨w, σ, b⟩ := t
    cases b
    · simp only [Bond.plus, Bool.false_eq_true, ↓reduceIte] at hs hp
      simp only [Config.val, Bool.false_eq_true, ↓reduceIte, GField.toConfig]
      exact (continuous_subtype_val.comp_continuousOn
        (hf σ (w - unit m σ) hp (by rwa [sub_add_cancel]))).inv
    · simp only [Bond.plus, ↓reduceIte] at hs hp
      simp only [Config.val, ↓reduceIte, GField.toConfig]
      exact continuous_subtype_val.comp_continuousOn (hf σ w hs hp)

section Block

/-- If a closed set `K` meets each of the sets `T i` in a closed set, it meets their intersection
in a closed set. -/
theorem isClosed_inter_iInter_of_inter {X : Type*} {ι : Sort*} [TopologicalSpace X] {K : Set X}
    {T : ι → Set X} (hK : IsClosed K) (h : ∀ i, IsClosed (K ∩ T i)) :
    IsClosed (K ∩ ⋂ i, T i) := by
  have e : K ∩ ⋂ i, T i = K ∩ ⋂ i, (K ∩ T i) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h ↦ ⟨h.1, fun i ↦ ⟨h.1, h.2 i⟩⟩, fun h ↦ ⟨h.1, fun i ↦ (h.2 i).2⟩⟩
  rw [e]
  exact hK.inter (isClosed_iInter h)

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {L : ℕ} [NeZero (L * n)]

/-- The centre `c₋ = L y` of the first block of a bond lies in the two blocks of the bond, for odd
`L` and a block lattice with two points per side. -/
theorem blockPair_scaleSite (hL : Odd L) (hn : 2 ≤ n) (μ : Fin 4) (y : Site n) :
    blockPair L μ y (scaleSite L y) := by
  obtain ⟨k, rfl⟩ := hL
  have hk : (2 * k + 1) / 2 = k := by omega
  have hn2 : 4 * k + 2 ≤ (2 * k + 1) * n := by nlinarith
  have h := AxialReference.bm_ofs (y := scaleSite (2 * k + 1) y) hn2 (inM_zero k)
  rw [ofs_zero] at h
  rw [blockPair, hk]
  exact Or.inl h

/-- The centre `c₊ = L (y + e_μ)` of the second block of a bond lies in the two blocks of the
bond, for odd `L` and a block lattice with two points per side. -/
theorem blockPair_ofs_single (hL : Odd L) (hn : 2 ≤ n) (μ : Fin 4) (y : Site n) :
    blockPair L μ y (ofs (scaleSite L y) (Pi.single μ (L : ℤ))) := by
  obtain ⟨k, rfl⟩ := hL
  have hk : (2 * k + 1) / 2 = k := by omega
  have hn2 : 4 * k + 2 ≤ (2 * k + 1) * n := by nlinarith
  have h := AxialReference.bp_ofs (y := scaleSite (2 * k + 1) y) hn2
    (AxialReference.inP_shift (μ := μ) (inM_zero k))
  rw [add_zero] at h
  rw [blockPair, hk]
  exact Or.inr h

/-- For an odd `L`, the paths of `def:block-paths` of a bond `c` and the bond `[c]` itself run in
the two blocks `B(c₋) ∪ B(c₊)`. -/
theorem blockPair_of_mem_blockPaths (hL : Odd L) (hn : 2 ≤ n) (μ : Fin 4)
    (y : Site n) :
    ∀ x : Pts (L / 2),
      (∀ Γ, ∀ t ∈ stair (scaleSite L y) (offP (L / 2) x) (ordG (L / 2) x Γ) 0,
        blockPair L μ y t.site ∧ blockPair L μ y t.plus) ∧
      (∀ t ∈ segZ μ (ofs (scaleSite L y) (offP (L / 2) x)) (L : ℤ),
        blockPair L μ y t.site ∧ blockPair L μ y t.plus) ∧
      (∀ Γ', ∀ t ∈ stair (ofs (scaleSite L y) (Pi.single μ (L : ℤ))) (offP (L / 2) x)
          (ordG (L / 2) x Γ') 0, blockPair L μ y t.site ∧ blockPair L μ y t.plus) ∧
      (∀ t ∈ segZ μ (scaleSite L y) (L : ℤ),
        blockPair L μ y t.site ∧ blockPair L μ y t.plus) := by
  obtain ⟨h, rfl⟩ := hL
  have hn2 : 4 * h + 2 ≤ (2 * h + 1) * n := by
    have := Nat.mul_le_mul_left (2 * h + 1) hn
    omega
  unfold blockPair
  generalize hk : (2 * h + 1) / 2 = k
  obtain rfl : h = k := by omega
  intro x
  have hnd : ∀ Γ, (ordG h x Γ).Nodup := fun Γ ↦ (ordG_perm h x Γ).nodup_iff.2 (by decide)
  refine ⟨fun Γ ↦ (StraightExtension.paths_in hn2 μ (offP_inM h x) _ (hnd Γ)).1,
    (StraightExtension.paths_in hn2 μ (offP_inM h x) [] List.nodup_nil).2.2,
    fun Γ' ↦ (StraightExtension.paths_in hn2 μ (offP_inM h x) _ (hnd Γ')).2.1, ?_⟩
  have := (StraightExtension.paths_in (y := scaleSite (2 * h + 1) y) hn2 μ (inM_zero h) []
    List.nodup_nil).2.2
  rwa [ofs_zero] at this

/-- For an odd `L`, the bonds of the loops `ℓ_c(x, Γ, Γ')` of a bond `c` have both ends in the two
blocks `B(c₋) ∪ B(c₊)` (Core, `def:block-paths`). -/
theorem blockPair_of_mem_lpathZ (hL : Odd L) (hn : 2 ≤ n) {μ : Fin 4} {y : Site n}
    {x : Pts (L / 2)} {Γ Γ' : Ords (offP (L / 2) x)} {t : Bond (L * n)}
    (ht : t ∈ lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ') :
    blockPair L μ y t.site ∧ blockPair L μ y t.plus := by
  obtain ⟨h1, h2, h3, h4⟩ := blockPair_of_mem_blockPaths hL hn μ y x
  have hrv : ∀ γ : List (Bond (L * n)), (∀ t ∈ γ, blockPair L μ y t.site ∧
      blockPair L μ y t.plus) → ∀ t ∈ RegularAverages.rv γ,
      blockPair L μ y t.site ∧ blockPair L μ y t.plus := by
    intro γ hγ t ht
    simp only [RegularAverages.rv, List.mem_reverse, List.mem_map] at ht
    obtain ⟨t', ht', rfl⟩ := ht
    rw [Bond.rev_site, Bond.rev_plus]
    exact (hγ t' ht').symm
  simp only [lpathZ, List.mem_append] at ht
  rcases ht with ((ht | ht) | ht) | ht
  exacts [h1 Γ t ht, h2 t ht, hrv _ (h3 Γ') t ht, hrv _ h4 t ht]

/-- For an odd `L`, the loops `ℓ_c(x, Γ, Γ')` of a bond have at most `6L` bonds. -/
theorem length_lpathZ_le (hL : Odd L) (c : Site (L * n)) (μ : Fin 4) (x : Pts (L / 2))
    (Γ Γ' : Ords (offP (L / 2) x)) :
    (lpathZ c μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ').length ≤ 6 * L := by
  have h := length_lpath c μ (offP (L / 2)) (ordG (L / 2)) (offP_inM (L / 2)) (ordG_perm (L / 2))
    x Γ Γ'
  rw [Nat.two_mul_div_two_add_one_of_odd hL] at h
  exact h

/-- **Locality of the loops of a bond**, as an equality: two configurations which agree on the
positive bonds with both ends in the two blocks `B(c₋) ∪ B(c₊)` of the bond `c` have the same
holonomies along the loops `ℓ_c(x, Γ, Γ')` of `c`, for an odd `L`.  Upstream's
`CoreLean.hol_lpath_congr_on_box` is the same statement on its box of the two blocks. -/
theorem _root_.CoreLean.Config.hol_lpathZ_congr (hL : Odd L) (hn : 2 ≤ n) {μ : Fin 4}
    {y : Site n} {U U' : Config N (L * n)}
    (h : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) → U σ w = U' σ w)
    (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)) :
    U.hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ') =
      U'.hol (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ') :=
  StraightExtension.hol_congr_of _ fun _ ht ↦ Config.val_eq_of_forall_pos
    (blockPair_of_mem_lpathZ hL hn ht).1 (blockPair_of_mem_lpathZ hL hn ht).2 h

/-- **The loops of a bond lie in the ball for both or neither** of two configurations which agree
on the positive bonds with both ends in the two blocks `B(c₋) ∪ B(c₊)` of the bond, for an odd
`L` (`Config.hol_lpathZ_congr`). -/
theorem _root_.CoreLean.Config.avgLoopsLtAt_congr {r : ℝ} (hL : Odd L) (hn : 2 ≤ n) {μ : Fin 4}
    {y : Site n} {U U' : Config N (L * n)}
    (h : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) → U σ w = U' σ w) :
    U.AvgLoopsLtAt r L μ y ↔ U'.AvgLoopsLtAt r L μ y := by
  simp only [Config.AvgLoopsLtAt, Config.hol_lpathZ_congr hL hn h]

variable {X : Type*} [TopologicalSpace X] {f : X → GField G (L * n)} {s : Set X}

omit [CompactSpace G.carrier] in
/-- **Locality of the loops of a bond**: the holonomies of the loops of the bond `c` depend
continuously on a parameter if the values of the field on the bonds of `B(c₋) ∪ B(c₊)` do. -/
theorem continuousOn_hol_lpathZ (hL : Odd L) (hn : 2 ≤ n) (μ : Fin 4) (y : Site n)
    (hf : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) →
      ContinuousOn (fun a ↦ f a σ w) s) (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)) :
    ContinuousOn (fun a ↦ (f a).toConfig.hol
      (lpathZ (scaleSite L y) μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ')) s :=
  continuousOn_hol_of_forall hf _ fun _ ht ↦ blockPair_of_mem_lpathZ hL hn ht

omit [CompactSpace G.carrier] in
/-- The parameters at which the loops of a bond lie in the ball form a closed subset of a closed
set on which the values of the field on the bonds of the two blocks are continuous. -/
theorem isClosed_inter_avgLoopsAt (hL : Odd L) (hn : 2 ≤ n) (μ : Fin 4) (y : Site n)
    (hs : IsClosed s) (hf : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) →
      ContinuousOn (fun a ↦ f a σ w) s) :
    IsClosed (s ∩ {a | (f a).toConfig.AvgLoopsAt r L μ y}) := by
  simp only [Config.AvgLoopsAt, Set.ofPred_forall]
  refine isClosed_inter_iInter_of_inter hs fun x ↦ isClosed_inter_iInter_of_inter hs fun Γ ↦
    isClosed_inter_iInter_of_inter hs fun Γ' ↦ ?_
  exact (continuousOn_hol_lpathZ hL hn μ y hf x Γ Γ').preimage_isClosed_of_isClosed hs
    (isClosed_le ((Units.continuous_val.sub continuous_const).norm) continuous_const)

/-- **Locality of the average**: the value `M(U)(c)` of the average at a bond `c` depends
continuously on a parameter on a set on which the values of the field on the bonds of the two
blocks `B(c₋) ∪ B(c₊)` are continuous and the loops of `c` lie in the ball of radius `r_G`. -/
theorem continuousOn_blockAverage_apply (hL : Odd L) (hn : 2 ≤ n) (μ : Fin 4)
    (y : Site n) (hf : ∀ σ w, blockPair L μ y w → blockPair L μ y (w + unit _ σ) →
      ContinuousOn (fun a ↦ f a σ w) s) (hs : ∀ a ∈ s, (f a).toConfig.AvgLoopsAt r L μ y) :
    ContinuousOn (fun a ↦ blockAverage G hr L (f a) μ y) s := by
  refine (Topology.IsInducing.subtypeVal.continuousOn_iff).2 ?_
  simp only [Function.comp_def, coe_blockAverage_apply, Config.blockAverage, avgG, avgZ]
  have hp := blockPair_of_mem_blockPaths hL hn μ y
  refine Average.continuousOn_avg_inBall_of_continuousOn hr.lt_one
    (fun x Γ ↦ continuousOn_hol_of_forall hf _ ((hp x).1 Γ))
    (fun x ↦ continuousOn_hol_of_forall hf _ (hp x).2.1)
    (fun x Γ' ↦ continuousOn_hol_of_forall hf _ ((hp x).2.2.1 Γ'))
    (continuousOn_hol_of_forall hf _ (hp (fun _ ↦ 0)).2.2.2) fun a ha x Γ Γ' ↦ ?_
  rw [loop_eq_holZ]
  exact hs a ha x Γ Γ'

end Block

end Locality

/-! ### The blocks of the two ends of a bond -/

section Blocks

open AxialReference Blocks

variable {h p : ℕ} [NeZero p]

/-- A point of the block `B(c₋)` of `c₋ = L y`, `L = 2h + 1`, lies in the block of `y`. -/
theorem blockIdx_of_bm [NeZero ((2 * h + 1) * p)] {y : Site p} {w : Site ((2 * h + 1) * p)}
    (hw : Bm (scaleSite (2 * h + 1) y) h w) (σ : Fin 4) :
    blockIdx (2 * h + 1) p (w σ) = y σ := by
  rw [← cd_sub_blockCtr_le_iff_eq rfl (odd_two_mul_add_one h),
    show (2 * h + 1 - 1) / 2 = h by omega]
  have e : w σ - blockCtr (2 * h + 1) (y σ) =
      ((rep (scaleSite (2 * h + 1) y) h w σ : ℤ) : ZMod ((2 * h + 1) * p)) := by
    rw [rep_cast]
    rfl
  rw [e]
  refine (cd_intCast_le _).trans ?_
  have h1 := hw σ
  rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
  constructor <;> omega

/-- A point of the block `B(c₊)` of `c₊ = L (y + e_μ)` lies in the block of `y + e_μ`. -/
theorem blockIdx_of_bp [NeZero ((2 * h + 1) * p)] {y : Site p} {μ : Fin 4}
    {w : Site ((2 * h + 1) * p)} (hw : Bp (scaleSite (2 * h + 1) y) h μ w) (σ : Fin 4) :
    blockIdx (2 * h + 1) p (w σ) = (y + unit p μ) σ := by
  rw [← cd_sub_blockCtr_le_iff_eq rfl (odd_two_mul_add_one h),
    show (2 * h + 1 - 1) / 2 = h by omega]
  by_cases hσ : σ = μ
  · subst hσ
    have hc : blockCtr (2 * h + 1) ((y + unit p σ) σ) =
        (((2 * h + 1 : ℕ) * ((y σ).val + 1 : ℕ) : ℤ) : ZMod ((2 * h + 1) * p)) := by
      refine blockCtr_eq_intCast rfl ?_
      simp [unit]
    have e : w σ - blockCtr (2 * h + 1) ((y + unit p σ) σ) =
        ((rep (scaleSite (2 * h + 1) y) h w σ - (2 * h + 1 : ℕ) : ℤ) :
          ZMod ((2 * h + 1) * p)) := by
      rw [hc, Int.cast_sub, rep_cast]
      simp only [scaleSite]
      push_cast
      ring
    rw [e]
    refine (cd_intCast_le _).trans ?_
    have h1 := (hw σ).2 rfl
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
    push_cast
    constructor <;> omega
  · have e : w σ - blockCtr (2 * h + 1) ((y + unit p μ) σ) =
        ((rep (scaleSite (2 * h + 1) y) h w σ : ℤ) : ZMod ((2 * h + 1) * p)) := by
      rw [rep_cast, Pi.add_apply, unit, Pi.single_eq_of_ne hσ, add_zero]
      rfl
    rw [e]
    refine (cd_intCast_le _).trans ?_
    have h1 := (hw σ).1 hσ
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
    constructor <;> omega

end Blocks

/-- A site of one of the two blocks of a bond lies in the block of one of the ends of the bond,
for an odd `L`. -/
theorem blockIdx_of_blockPair {L p : ℕ} (hL : Odd L) [NeZero p] [NeZero (L * p)] {μ : Fin 4}
    {y : Site p} {w : Site (L * p)} (hw : blockPair L μ y w) :
    (∀ σ, blockIdx L p (w σ) = y σ) ∨ ∀ σ, blockIdx L p (w σ) = (y + unit p μ) σ := by
  obtain ⟨h, rfl⟩ := hL
  have hh : (2 * h + 1) / 2 = h := by omega
  unfold blockPair at hw
  rw [hh] at hw
  rcases hw with hw | hw
  · exact Or.inl (blockIdx_of_bm hw)
  · exact Or.inr (blockIdx_of_bp hw)

end WilsonLoop

end CoreLean
