module

public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TensorDivergenceDomain
public import CoreLean.WilsonLoop.Core.DivergenceFormsGrid
public import CoreLean.WilsonLoop.Core.SingleLayerHolder
public import CoreLean.WilsonLoop.Core.SourceMapLocality
import CoreLean.RetainedUnitLinearisingStep
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunCubeLipschitz
import CoreLean.WilsonLoop.Core.TwoRunFieldA
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects

/-!
# Small tensor divergences near `Z(σ)` in the norms of a step of two runs

Supplement `lem:tensor-divergence`(i): a `1`-form which near `Z(σ)` is the divergence of a small
tensor in flat gauges, up to a small `1`-form, is there the `1`-form of a source in divergence form
which is small in the norm `‖·‖_{β,1}` on `Y(σ)`.

## Main definitions

* `TwoRunStep.IsTensorFormNear`: the tensor form of a `1`-form of run A near a site, in a gauge in
  which `Ũ` is near `1` (Supplement `eq:tensor-form`).

## Main statements

* `exists_forms_of_tensorFrames_near`, `exists_source_of_tensorFrames`: the lemma on a
  sequence with one layer, near any set, for a gauge field and for a configuration which lies in `G`
  near the set only.
* `TwoRunStep.IsTensorFormNear.mono` restricts the ball and enlarges the bounds.
* `TwoRunStep.exists_source_of_isTensorFormNear` uses frames of radius `7a_n/4` for small `α`.
* `TwoRunStep.exists_source_of_isTensorFormNear_of_largeRadius` uses frames of radius `13a_n/4`
  for every step.

## Implementation notes

* The source asks for a frame on every cube `□̃⁹ ⊆ Y(σ)`.  Here frames are asked near `Z(σ)` only,
  on balls of radius `7a_n/4` or `13a_n/4`. The cells of the partition of unity have side `a_n`.
* The configuration `Ũ` has values in `G` near `Z(σ)` only, and the norms test arbitrary shortest
  paths.  The triple is built for the configuration which is `Ũ` where `Ũ` lies in `G` and `1`
  elsewhere.  Its forms vanish beyond `5a_n/2` from `Z(σ)`, so a path of length `≤ a_n` which
  starts or ends in their support runs where the two configurations agree.

## References

* Supplement `lem:tensor-divergence`(i), `eq:tensor-form`, `prop:two-run-gradients`.
* Core `eq:divergence-source-norm`, `eq:local-divergence-size`, `eq:holder`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceIndex WilsonLoop

namespace WilsonLoop

open PairConcrete WalkLocal WalkFamilies TensorDivergence CubeGrid

/-- The grid of a sequence of domains (Core `def:lattices`). -/
local notation "grid[" S "]" => ChangeOfBase.grid (hS S) (SeqDom.mT S) (SeqDom.k S)

/-! ### Small tensor divergences near a set, on a sequence with one layer -/

section OneLayer

variable {N : ℕ} {G : GaugeGroup N} {β α B η : ℝ}
variable {S : SeqDom} {n : ℕ} [NeZero (hS S)] [NeZero S.mT]

omit [NeZero (hS S)] [NeZero S.mT] in
/-- The distance of two sites in the unit `a_n = L^n a₀`. -/
private theorem dist_ef_le_div_mul_sp {x y : Site (SequenceAverages.N0 S)} {a b : ℕ} (hb : 0 < b)
    (h : b * Blocks.dinf x y ≤ a * S.L ^ n) :
    dist (S.ef x) (S.ef y) ≤ a / b * sp S.L S.k n := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h' : (b : ℝ) * Blocks.dinf x y ≤ a * (S.L : ℝ) ^ n := by exact_mod_cast h
  rw [dist_ef_eq, sp, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (a0_pos S).le
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' hb').2 h'

/-- The side of the cells of the scale `n` is `L^n`. -/
private theorem side_cells (hn : n ≤ S.k) :
    (grid[S].cells n hn).side = S.L ^ n :=
  congrArg (· ^ n) (L_eq S).symm

/-- The sites next to the patch of a cell of side `a_n` lie within `7a_n/4` of its centre. -/
theorem dist_centre_le_of_mem_siteNbhd_tensorPatch (hn : n ≤ S.k) (hLn : 2 ≤ S.L ^ n)
    {q : (grid[S].cells n hn).Idx} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ siteNbhd ((grid[S].cells n hn).tensorPatch univ q) 1) :
    dist (S.ef x) (S.ef ((grid[S].cells n hn).centre q)) ≤
      7 / 4 * sp S.L S.k n := by
  have h := four_mul_dinf_centre_le_of_mem_siteNbhd_tensorPatch (by rwa [side_cells]) hx
  rw [side_cells] at h
  exact_mod_cast dist_ef_le_div_mul_sp (by norm_num) h

omit [NeZero (hS S)] [NeZero S.mT] in
/-- A site near a site near `Z` is near `Z`. -/
private theorem exists_dist_le_of_dist_le {Z : Set (Tor (ellT S.L S.mT))} {r r' R : ℝ}
    {x y : Site (SequenceAverages.N0 S)} (hy : ∃ p ∈ Z, dist (S.ef y) p ≤ r)
    (hxy : dist (S.ef x) (S.ef y) ≤ r') (hR : r' + r ≤ R) : ∃ p ∈ Z, dist (S.ef x) p ≤ R :=
  let ⟨p, hp, hd⟩ := hy
  ⟨p, hp, (dist_triangle _ _ _).trans ((add_le_add hxy hd).trans hR)⟩

/-- `28 a₀ ≤ a_n` for `n ≥ 1` and `L ≥ 28`. -/
private theorem mul_a0_le_sp {S : SeqDom} {n : ℕ} (hn₁ : 1 ≤ n) (hL : 28 ≤ S.L) :
    28 * a0 S ≤ sp S.L S.k n :=
  mul_le_mul_of_nonneg_right
    (by exact_mod_cast hL.trans (Nat.le_self_pow (by omega) _)) (a0_pos S).le

/-- **Small tensor divergences near a set, for a gauge field** (Supplement
`lem:tensor-divergence`(i)): if the `1`-form `g` has the tensor form of Supplement `eq:tensor-form`
on the patch of every cell of side `a_n` whose centre is within `a_n` of `Z`, there are forms with
the five numbers of Supplement `lem:tensor-divergence`(iii) on the torus, which vanish beyond
`5a_n/2` from `Z`, and the `1`-form of which is `g` within `4a₀` of `Z`. -/
theorem exists_forms_of_tensorFrames_near (hG : G.LieInput) (hn₁ : 1 ≤ n) (hn : n ≤ S.k)
    (hL : 28 ≤ S.L) {Z : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    (hV : LatticeKappa.IsGField G V) {g : Form1 N (SequenceAverages.N0 S)}
    (hβ : 0 < β) (hβ' : β < 1) (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hf : ∀ q : (grid[S].cells n hn).Idx,
      (∃ p ∈ Z, dist (S.ef ((grid[S].cells n hn).centre q)) p ≤ sp S.L S.k n) →
        HasTensorFrame (S := grid[S]) G G.lieC n V g
          ((grid[S].cells n hn).tensorPatch univ q) α B η) :
    ∃ (F : SecondEntryForms N (SequenceAverages.N0 S)) (g' : Form1 N (SequenceAverages.N0 S)),
      F.IsFormFrom G.lieC (aC S) V univ g' ∧
      (∀ μ x, (∃ p ∈ Z, dist (S.ef x) p ≤ 4 * a0 S) → g' μ x = g μ x) ∧
      F.IsOfSizeOn (S := grid[S]) V univ univ n β (2 ^ 22 * (1 + CS β) * (1 + α) * B *
        ((a0 S / sp S.L S.k n) ^ (1 - β) + η)) ∧
      ∀ x, (¬∃ p ∈ Z, dist (S.ef x) p ≤ 5 / 2 * sp S.L S.k n) →
        F.ψ x = 0 ∧ (∀ i μ, F.K i μ x = 0) ∧ ∀ μ, F.p μ x = 0 := by
  classical
  let d := grid[S].cells n hn
  have hside : d.side = S.L ^ n := side_cells hn
  have hLn : 28 ≤ S.L ^ n := hL.trans (Nat.le_self_pow (by omega) _)
  have ha := a0_pos S
  have hat := mul_a0_le_sp (S := S) hn₁ hL
  let I : Finset d.Idx :=
    univ.filter fun q ↦ ∃ p ∈ Z, dist (S.ef (d.centre q)) p ≤ sp S.L S.k n
  have hI : I ⊆ d.inner univ := fun q _ ↦ mem_inner.2 (subset_univ _)
  obtain ⟨F, hF, hsize, -, hzero⟩ := exists_forms_of_tensorFrames G
    ((G.lieCSubmodule hG).restrictScalars ℝ) (fun _ hW _ ↦ GaugeGroup.Ad_mem_lieC_of_mem hW)
    grid[S] n hn univ isUnion_univ (by change 6 ≤ d.side; omega) V g
    (fun b _ ↦ hV b.1 b.2) hβ hβ' hα hB hη I hI fun q hq ↦ hf q (mem_filter.1 hq).2
  rw [ChangeOfBase.grid_spacing_zero_seq] at hF
  rw [tensorDivergenceSize, ChangeOfBase.grid_spacing_seq, ChangeOfBase.grid_spacing_seq,
    S.sp_zero] at hsize
  refine ⟨F, _, hF, fun μ x hx ↦ ?_, hsize, fun x hx ↦ ?_⟩
  · -- Near `Z` the weights of the cells in `I` sum to one.
    suffices hsum : ∑ q ∈ I, d.tensorPartition univ q x = 1 from
      (congrArg (· • g μ x) hsum).trans (one_smul _ _)
    rw [← sum_tensorPartition (d := d) isUnion_univ (by omega)
      (subset_siteNbhd univ 1 (mem_univ x))]
    refine sum_subset hI fun q _ hq ↦ by_contra fun hne ↦ hq ?_
    have hd := six_mul_dinf_centre_le_of_tensorPartition_ne_zero hne
    rw [hside] at hd
    exact mem_filter.2 ⟨mem_univ _, exists_dist_le_of_dist_le hx
      ((dist_comm _ _).trans_le (dist_ef_le_div_mul_sp (by norm_num) hd))
      (by push_cast; linarith)⟩
  · refine hzero x (mem_univ x) fun q hq ↦ lt_of_not_ge fun hd ↦ hx ?_
    have h₂ := two_mul_dinf_centre_le_of_cellDist_le hd
    rw [side_cells] at h₂
    exact exists_dist_le_of_dist_le (mem_filter.1 hq).2
      (dist_ef_le_div_mul_sp (by norm_num) h₂) (by push_cast; linarith)

/-- **Small tensor divergences near a set** (Supplement `lem:tensor-divergence`(i)), on a sequence
with one layer `n ≥ 1`.  Let the configuration `U` have values in `G` within `4a_n` of `Z`, and let
the `1`-form `g` have the tensor form of Supplement `eq:tensor-form` on the patch of every cell of
side `a_n` whose centre is within `a_n` of `Z`.  Then `g` is, at the bonds which begin within `4a₀`
of `Z`, the `1`-form of a source with values in `𝔤ᶜ` which vanishes off every set `Y` containing the
sites within `4a_n` of `Z`, and whose norm on `Y` has the factor `(a₀/a_n)^{1-β} + η`. -/
theorem exists_source_of_tensorFrames [NeZero N] (hG : G.LieInput) (h : S.IsFull n)
    (hn₁ : 1 ≤ n) (hn : n ≤ S.k) (hL : 28 ≤ S.L) {Z Y : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {g : Form1 N (SequenceAverages.N0 S)}
    (hβ : 0 < β) (hβ' : β < 1) (hα : 0 ≤ α) (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hU : ∀ x, (∃ p ∈ Z, dist (S.ef x) p ≤ 4 * sp S.L S.k n) → ∀ μ, U μ x ∈ G.carrier)
    (hY : ∀ x, (∃ p ∈ Z, dist (S.ef x) p ≤ 4 * sp S.L S.k n) → S.ef x ∈ Y)
    (hf : ∀ q : (grid[S].cells n hn).Idx,
      (∃ p ∈ Z, dist (S.ef ((grid[S].cells n hn).centre q)) p ≤ sp S.L S.k n) →
        HasTensorFrame (S := grid[S]) G G.lieC n U g
          ((grid[S].cells n hn).tensorPatch univ q) α B η) :
    ∃ t, RetainedTripleSetLieSource (S := S) (G := G) Y t ∧
      retainedTripleSetSourceNorm (S := S) Y U (fun _ ↦ 1) β t ≤
        5 * (2 ^ 22 * (1 + CS β) * (1 + α) * B * ((a0 S / sp S.L S.k n) ^ (1 - β) + η)) ∧
      ∀ μ x, (∃ p ∈ Z, dist (S.ef x) p ≤ 4 * a0 S) →
        retainedTripleSource (S := S) U t μ x = g μ x := by
  classical
  have ht : 0 < sp S.L S.k n := Lattices.sp_pos S.Lpos n
  have hat := mul_a0_le_sp (S := S) hn₁ hL
  have hLn : 2 ≤ S.L ^ n := (by omega : 2 ≤ S.L).trans (Nat.le_self_pow (by omega) _)
  -- Replace `U` by `1` at the bonds where it does not lie in `G`.
  let V := RetainedUnit.gExt G U
  have hV : LatticeKappa.IsGField G V := RetainedUnit.gExt_isG G _
  have hUV (x) (hx : ∃ p ∈ Z, dist (S.ef x) p ≤ 4 * sp S.L S.k n) (μ) : U μ x = V μ x :=
    (RetainedUnit.gExt_eq (hU x hx μ)).symm
  obtain ⟨F, g', hF, hg', hsize, hzero⟩ := exists_forms_of_tensorFrames_near hG hn₁ hn hL hV
    hβ hβ' hα hB hη fun q hq ↦ (hf q hq).congr fun x hx ↦ hUV x
      (exists_dist_le_of_dist_le hq (dist_centre_le_of_mem_siteNbhd_tensorPatch hn hLn hx)
        (by linarith))
  have hu (x) : x ∈ siteNbhd (univ : Finset (Site (SequenceAverages.N0 S))) 1 :=
    subset_siteNbhd _ _ (mem_univ x)
  refine ⟨(F.K, F.ψ, F.p), ⟨⟨fun i j x ↦ hF.K_mem x (hu x) i j,
    fun i j x ↦ hF.K_antisymm x (hu x) j i, fun x ↦ hF.ψ_mem x (hu x),
    fun i x ↦ hF.p_mem x (mem_univ x) i⟩, fun x hx ↦ ?_⟩, ?_, fun μ x hx ↦ ?_⟩
  · obtain ⟨hψ, hK, hp⟩ := hzero x fun hx' ↦ hx (hY x
      (exists_dist_le_of_dist_le hx' (dist_self _).le (by linarith)))
    exact ⟨hK, hψ, hp⟩
  · -- A path of length `≤ a_n` from the support of the forms runs where `U = V`.
    rw [retainedTripleSetSourceNorm_congr_of_support (V' := V) h.sc_eq _ _ fun x hx z hz ↦
      hUV z (exists_dist_le_of_dist_le (by_contra fun hfar ↦ ?_)
        (dist_ef_le_div_mul_sp (n := n) (a := 1) one_pos (by rwa [one_mul, one_mul]))
        (by push_cast; linarith : _ + 5 / 2 * sp S.L S.k n ≤ _))]
    · exact retainedTripleSetSourceNorm_le_of_isOfSizeOn h.sc_eq hsize
    · obtain ⟨hψ, hK, -⟩ := hzero x hfar
      rcases hx with ⟨i, j, hx⟩ | hx
      exacts [hx (hK i j), hx hψ]
  · rw [retainedTripleSource_congr_of_dist (V' := V) _ μ fun z hz ↦
      hUV z (exists_dist_le_of_dist_le hx hz (by linarith)), ← hg' μ x hx]
    exact (hF.eq x (mem_univ x) μ).symm

end OneLayer

/-! ### Run A of a step of two runs -/

namespace TwoRunStep

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The tensor form of a `1`-form `g` of run A near a site `x₀`** (Supplement `eq:tensor-form`):
in the gauge `v`, and within the distance `R` of `x₀`, the configuration `Ũ` has values in `G` and
is within `δ a₀/a_n` of `1`, and `Ad_v g` is the divergence of the tensor `Υ`, which need not be
antisymmetric, up to the `1`-form `q`.  The tensor is bounded by `B a₀ a_n^{-3}` and `q` by
`B η a_n^{-3}`, and both have values in `𝔤ᶜ`.  The differences are those of the trivial
configuration. The source takes `δ = 1`, with the gauge bound on `□̃⁹` and the equation and
the bound on `p̃` (here `q`) on `□̃⁸`. Here one radius `R` serves both regions. -/
structure IsTensorFormNear (T : TwoRunStep hG ν) (g : Form1 N (SequenceAverages.N0 T.A))
    (v : Site (SequenceAverages.N0 T.A) → GLN)
    (Υ : Form2 N (SequenceAverages.N0 T.A)) (q : Form1 N (SequenceAverages.N0 T.A))
    (x₀ : Site (SequenceAverages.N0 T.A)) (R δ B η : ℝ) : Prop where
  /-- The gauge has values in `G`. -/
  mem : ∀ x, v x ∈ G.carrier
  /-- `Ũ^v` has values in `G` and `‖Ũ^v - 1‖ ≤ δ a₀/a_n` near `x₀`. -/
  flat : ∀ ρ x, dist (T.A.ef x) (T.A.ef x₀) ≤ R →
    (T.quadA.U.gauge v) ρ x ∈ G.carrier ∧
    ‖((T.quadA.U.gauge v) ρ x : Mat) - 1‖ ≤ δ * (a0 T.A / T.spacing)
  /-- The tensor has values in `𝔤ᶜ`. -/
  tensor_mem : ∀ ρ μ x, Υ ρ μ x ∈ G.lieC
  /-- `a_n³ ‖Υ‖_∞ ≤ B a₀`. -/
  tensor_le : ∀ ρ μ x, T.spacing ^ 3 * ‖Υ ρ μ x‖ ≤ B * a0 T.A
  /-- The `1`-form `q` has values in `𝔤ᶜ` near `x₀`. -/
  value_mem : ∀ μ x, dist (T.A.ef x) (T.A.ef x₀) ≤ R → q μ x ∈ G.lieC
  /-- `a_n³ ‖q‖_∞ ≤ B η` near `x₀`. -/
  value_le : ∀ μ x, dist (T.A.ef x) (T.A.ef x₀) ≤ R → T.spacing ^ 3 * ‖q μ x‖ ≤ B * η
  /-- `(Ad_v g)_μ = ∑_ρ ∂*_ρ Υ_{ρμ} + q_μ` near `x₀`. -/
  eq : ∀ μ x, dist (T.A.ef x) (T.A.ef x₀) ≤ R →
    Ad (v x) (g μ x) = Ds1 (aC T.A) 1 (fun ρ ↦ Υ ρ μ) x + q μ x

/-- Supplement `eq:tensor-form` persists on a smaller ball with larger bounds for the
gauge, tensor and remainder. -/
theorem IsTensorFormNear.mono {T : TwoRunStep hG ν} {g : Form1 N (SequenceAverages.N0 T.A)}
    {v : Site (SequenceAverages.N0 T.A) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {Υ : Form2 N (SequenceAverages.N0 T.A)} {q : Form1 N (SequenceAverages.N0 T.A)}
    {x₀ : Site (SequenceAverages.N0 T.A)} {R R' δ δ' B B' η η' : ℝ}
    (h : T.IsTensorFormNear g v Υ q x₀ R δ B η) (hR : R' ≤ R) (hδ : δ ≤ δ') (hB : B ≤ B')
    (hη : η ≤ η') (hB₀ : 0 ≤ B) (hη₀ : 0 ≤ η') :
    T.IsTensorFormNear g v Υ q x₀ R' δ' B' η' where
  mem := h.mem
  flat i x hx := (h.flat i x (hx.trans hR)).imp_right fun he ↦ he.trans
    (mul_le_mul_of_nonneg_right hδ (div_nonneg (a0_pos _).le T.spacing_pos.le))
  tensor_mem := h.tensor_mem
  tensor_le i j x := (h.tensor_le i j x).trans (mul_le_mul_of_nonneg_right hB (a0_pos _).le)
  value_mem i x hx := h.value_mem i x (hx.trans hR)
  value_le i x hx := (h.value_le i x (hx.trans hR)).trans
    ((mul_le_mul_of_nonneg_left hη hB₀).trans (mul_le_mul_of_nonneg_right hB hη₀))
  eq i x hx := h.eq i x (hx.trans hR)

/-- **Tensor forms in one gauge subtract** (Supplement `eq:tensor-form`).  The bounds `η ≤ η'` of
the two `1`-forms may differ: the first form keeps `η` and the difference has `η'`, both with the
number `2B`. -/
theorem IsTensorFormNear.sub {T : TwoRunStep hG ν} {v x₀ R δ B η η' g g' Y Y' p p'}
    (h : T.IsTensorFormNear g v Y p x₀ R δ B η)
    (h' : T.IsTensorFormNear g' v Y' p' x₀ R δ B η') (hB : 0 ≤ B)
    (hη : 0 ≤ η) (hle : η ≤ η') :
    T.IsTensorFormNear g v Y p x₀ R δ (2 * B) η ∧
    T.IsTensorFormNear (g - g') v (Y - Y') (p - p') x₀ R δ (2 * B) η' := by
  have a := a0_pos T.A
  have hb : B ≤ 2 * B := by linarith
  have sub {Z Z' : Mat} {d : ℝ} (hz : T.spacing ^ 3 * ‖Z‖ ≤ B * d)
      (hz' : T.spacing ^ 3 * ‖Z'‖ ≤ B * d) : T.spacing ^ 3 * ‖Z - Z'‖ ≤ 2 * B * d := by
    apply (mul_le_mul_of_nonneg_left (norm_sub_le Z Z') (pow_nonneg T.spacing_pos.le 3)).trans
    rw [mul_add, mul_assoc, two_mul]
    exact add_le_add hz hz'
  refine ⟨{ h with
    tensor_le := fun i μ x ↦ (h.tensor_le i μ x).trans (mul_le_mul_of_nonneg_right hb a.le)
    value_le := fun μ x hx ↦ (h.value_le μ x hx).trans (mul_le_mul_of_nonneg_right hb hη) },
    h.mem, h.flat, fun i μ x ↦ (G.lieCSubmodule hG).sub_mem
      (h.tensor_mem i μ x) (h'.tensor_mem i μ x),
    fun i μ x ↦ sub (h.tensor_le i μ x) (h'.tensor_le i μ x),
    fun μ x hx ↦ (G.lieCSubmodule hG).sub_mem (h.value_mem μ x hx) (h'.value_mem μ x hx),
    fun μ x hx ↦ sub ((h.value_le μ x hx).trans (mul_le_mul_of_nonneg_left hle hB))
      (h'.value_le μ x hx), ?_⟩
  intro μ x hx
  rw [Pi.sub_apply, Pi.sub_apply, Ad_sub, h.eq μ x hx, h'.eq μ x hx, add_sub_add_comm]
  exact congrArg (· + (p μ x - p' μ x)) (congrFun (map_sub
    (SequenceOperators.Ds1L (aC T.A) 1) (fun ρ ↦ Y ρ μ) (fun ρ ↦ Y' ρ μ)) x).symm

/-- **The tensor form near a site gives the frame of a patch** of Supplement
`lem:tensor-divergence`(iii), if the patch and the sites next to it lie in the ball. -/
theorem IsTensorFormNear.hasTensorFrame {T : TwoRunStep hG ν} [NeZero (hS T.A)] [NeZero T.A.mT]
    {g : Form1 N (SequenceAverages.N0 T.A)}
    {v : Site (SequenceAverages.N0 T.A) → GLN} {Υ : Form2 N (SequenceAverages.N0 T.A)}
    {q : Form1 N (SequenceAverages.N0 T.A)} {x₀ : Site (SequenceAverages.N0 T.A)} {R δ B η : ℝ}
    (h : T.IsTensorFormNear g v Υ q x₀ R δ B η) {P : Finset (Site (SequenceAverages.N0 T.A))}
    (hP : ∀ x ∈ siteNbhd P 1, dist (T.A.ef x) (T.A.ef x₀) ≤ R) :
    HasTensorFrame (S := grid[T.A]) G G.lieC T.n T.quadA.U g P δ B η := by
  have h₀ : grid[T.A].spacing 0 = a0 T.A := by
    rw [ChangeOfBase.grid_spacing_seq, T.A.sp_zero]
  have h₁ : grid[T.A].spacing T.n = T.spacing :=
    ChangeOfBase.grid_spacing_seq T.A T.n
  unfold HasTensorFrame
  rw [h₀, h₁]
  refine ⟨fun x ↦ ⟨v x, h.mem x⟩, Υ, q, fun b hb ↦ ?_,
    fun ρ μ x ↦ ⟨h.tensor_mem ρ μ x, h.tensor_le ρ μ x⟩, fun x hx μ ↦ ?_⟩
  · rw [mul_div_assoc]
    exact (h.flat b.1 b.2 (hP _ (mem_bondsIn.1 hb).1)).2
  · have hx' := hP x (subset_siteNbhd _ _ hx)
    exact ⟨h.value_mem μ x hx', h.value_le μ x hx', h.eq μ x hx'⟩

/-- **The margin of `Y(σ)` for run A** (Core `def:parameter-operators`(i)): the sites of run A
within `4a_n` of `Z(σ)` lie in `Y(σ)`. -/
theorem IsParameter.mem_region_of_dist_zA {T : TwoRunStep hG ν}
    {Yc : Set (Tor (ellT T.A.L T.A.mT))} {σ : Finset (Tor (ellT T.A.L T.A.mT))}
    {s : Tor (ellT T.A.L T.A.mT) → ℂ} (hs : T.IsParameter Yc σ s)
    {x : Site (SequenceAverages.N0 T.A)}
    (hx : ∃ p ∈ T.zA Yc σ, dist (T.A.ef x) p ≤ 4 * T.spacing) :
    T.A.ef x ∈ ParameterFamilies.region T.A T.m T.n Yc σ := by
  obtain ⟨p, hp, hd⟩ := hx
  obtain ⟨z, hz⟩ := T.shift.exists_fine_ef_eq x
  have ht := T.spacing_pos
  rw [← hz]
  refine hs.fine_mem_region_of_dist (x := x) (T.isFullA.mem_enlargement_of_dist hp (hd.trans ?_))
    (by rw [hz, dist_self]; positivity)
  have := T.A.sp_mono (Nat.le_succ T.n)
  unfold spacing
  linarith

section TensorSource

variable (T : TwoRunStep hG ν) {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
  {g : Form1 N (SequenceAverages.N0 T.A)} {B η : ℝ}

/-- The frame construction of Supplement `lem:tensor-divergence`(i) needs `Ũ ∈ G` only
within `4a_n` of `Z(σ)` and a frame covering each patch and its neighbours. -/
private theorem exists_source_of_isTensorFormNear_of_mem (hs : T.IsParameter Yc σ s)
    (hB : 0 ≤ B) (hη : 0 ≤ η) {R : ℝ} (hR : 7 / 4 * T.spacing ≤ R)
    (hg : ∀ x₀, (∃ p ∈ T.zA Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
      ∃ v Υ q, T.IsTensorFormNear g v Υ q x₀ R 1 B η)
    (hU : ∀ x, (∃ p ∈ T.zA Yc σ, dist (T.A.ef x) p ≤ 4 * T.spacing) →
      ∀ μ, T.quadA.U μ x ∈ G.carrier) :
    ∃ t, RetainedTripleSetLieSource (S := T.A) (G := G)
        (ParameterFamilies.region T.A T.m T.n Yc σ) t ∧
      retainedTripleSetSourceNorm (S := T.A) (ParameterFamilies.region T.A T.m T.n Yc σ)
        T.quadA.U (fun _ ↦ 1) ν.β t ≤
          5 * (2 ^ 22 * (1 + CS ν.β) * 2) * B * ((a0 T.A / T.spacing) ^ (1 - ν.β) + η) ∧
      ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
        retainedTripleSource (S := T.A) T.quadA.U t μ x = g μ x := by
  have := ChangeOfBase.neZero_hS T.A
  have := ChangeOfBase.neZero_mT T.A
  have hLn : 2 ≤ T.A.L ^ T.n :=
    (by have := T.twelve_le_L; omega : 2 ≤ T.A.L).trans
      (Nat.le_self_pow (by have := T.one_le_n; omega) _)
  obtain ⟨t, htL, htn, hte⟩ := exists_source_of_tensorFrames hG T.isFullA T.one_le_n T.n_le
    T.setting.L_ge ν.β_pos ν.β_lt_one zero_le_one hB hη hU
    (fun x hx ↦ hs.mem_region_of_dist_zA hx) fun q hq ↦
      let ⟨_, _, _, h⟩ := hg _ hq
      h.hasTensorFrame fun x hx ↦
        (dist_centre_le_of_mem_siteNbhd_tensorPatch T.n_le hLn hx).trans hR
  exact ⟨t, htL, htn.trans_eq (by unfold spacing; ring), hte⟩

/-- **Small tensor divergences for every step** (Supplement `lem:tensor-divergence`(i),
`def:two-run-step`(iv)). A ball of radius `13a_n/4` about a site within `a_n` of `Z(σ)` lies
inside the corresponding `□̃⁵` since `M_w ≥ 28`. The gauge bounds on these balls supply `Ũ ∈ G`
within `4a_n` of `Z(σ)` without further smallness of `α` or closedness of `G.mats`. The source
equation holds at bonds beginning within `4a₀` of `Z(σ)`. -/
theorem exists_source_of_isTensorFormNear_of_largeRadius (hs : T.IsParameter Yc σ s)
    (hB : 0 ≤ B) (hη : 0 ≤ η)
    (hg : ∀ x₀, (∃ p ∈ T.zA Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
      ∃ v Υ q, T.IsTensorFormNear g v Υ q x₀ (13 / 4 * T.spacing) 1 B η) :
    ∃ t, RetainedTripleSetLieSource (S := T.A) (G := G)
        (ParameterFamilies.region T.A T.m T.n Yc σ) t ∧
      retainedTripleSetSourceNorm (S := T.A) (ParameterFamilies.region T.A T.m T.n Yc σ)
        T.quadA.U (fun _ ↦ 1) ν.β t ≤
          5 * (2 ^ 22 * (1 + CS ν.β) * 2) * B * ((a0 T.A / T.spacing) ^ (1 - ν.β) + η) ∧
      ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
        retainedTripleSource (S := T.A) T.quadA.U t μ x = g μ x := by
  have ht := T.spacing_pos
  refine T.exists_source_of_isTensorFormNear_of_mem hs hB hη (R := 13 / 4 * T.spacing)
    (by linarith) hg ?_
  rintro x ⟨p, hp, hd⟩ μ
  -- Leave a margin of `a_n/8` on each side for rounding to a site of run A.
  obtain ⟨z, hzx, hzp⟩ := (GridMaps.exists_near_both_iff
    (a := 25 / 8 * T.spacing) (b := 7 / 8 * T.spacing) (by positivity) (by positivity)
    (T.A.ef x) p).2 (by linarith)
  obtain ⟨x₀, hx₀⟩ := GridMaps.exists_fine_near T.A z
  rw [← dist_eq_norm] at hx₀
  have ha : 28 * a0 T.A ≤ T.spacing := mul_a0_le_sp T.one_le_n T.setting.L_ge
  have hp₀ : dist (T.A.ef x₀) p ≤ T.spacing :=
    (dist_triangle_left _ _ z).trans (by linarith only [hx₀, hzp, ha, ht])
  have hx : dist (T.A.ef x) (T.A.ef x₀) ≤ 13 / 4 * T.spacing :=
    (dist_triangle_left _ _ z).trans (by linarith only [hzx, hx₀, ha, ht])
  obtain ⟨v, _, _, hv⟩ := hg x₀ ⟨p, hp, hp₀⟩
  have hmem := (hv.flat μ x hx).1
  rwa [Config.gauge, G.carrier.mul_mem_cancel_right (G.carrier.inv_mem (hv.mem _)),
    G.carrier.mul_mem_cancel_left (hv.mem _)] at hmem

end TensorSource

variable (hG ν) in
/-- **Small tensor divergences near `Z(σ)`** (Supplement `lem:tensor-divergence`(i), used for
`prop:two-run-gradients`): for `α ≤ c`, if the `1`-form `g` of run A has the tensor form
`IsTensorFormNear` with the numbers `B` and `η` on the ball of radius `7a_n/4` about every site
within `a_n` of `Z(σ)`, there is a source `𝔱 = (K', ψ', p')` with values in `𝔤ᶜ`, zero off `Y(σ)`,
with `D*_Ũ K' + D_Ũ ψ' + p' = g` at the bonds which begin within `4a₀` of `Z(σ)` and
`‖𝔱‖_{β,1} ≤ C B ((a₀/a_n)^{1-β} + η)` on `Y(σ)`.  The source asks for frames on all cubes
`□̃⁹ ⊆ Y(σ)`. The explicit constant comes from `exists_source_of_tensorFrames` with flatness
parameter `1`, giving `C = 5 · 2²² · (1 + C_S(β)) · 2`. -/
theorem exists_source_of_isTensorFormNear (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ (g : Form1 N (SequenceAverages.N0 T.A)) {B η : ℝ}, 0 ≤ B → 0 ≤ η →
        (∀ x₀, (∃ p ∈ T.zA Yc σ, dist (T.A.ef x₀) p ≤ T.spacing) →
          ∃ v Υ q, T.IsTensorFormNear g v Υ q x₀ (7 / 4 * T.spacing) 1 B η) →
        ∃ t, RetainedTripleSetLieSource (S := T.A) (G := G)
            (ParameterFamilies.region T.A T.m T.n Yc σ) t ∧
          retainedTripleSetSourceNorm (S := T.A) (ParameterFamilies.region T.A T.m T.n Yc σ)
            T.quadA.U (fun _ ↦ 1) ν.β t ≤ C * B * ((a0 T.A / T.spacing) ^ (1 - ν.β) + η) ∧
          ∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
            retainedTripleSource (S := T.A) T.quadA.U t μ x = g μ x := by
  obtain ⟨c, hc, _, -, H⟩ := exists_quadA_mem_carrier_and_plaq_sub_one_le hG ν hGc
  have hCS := LocalLaplacian.CS_pos ν.β_pos ν.β_lt_one
  refine ⟨c, hc, 5 * (2 ^ 22 * (1 + CS ν.β) * 2), by positivity,
    fun T hT Yc σ s hs g B η hB hη hg ↦ ?_⟩
  refine T.exists_source_of_isTensorFormNear_of_mem hs hB hη le_rfl hg ?_
  rintro x ⟨p, hp, hd⟩ μ
  have ht := T.spacing_pos
  refine (H T hT x fun z hz ↦ hs.fine_mem_of_dist_zB (T.zA_subset_zB hs hp) ?_).1 μ
  linarith [dist_triangle (T.shift.fine.ef z) (T.A.ef x) p, T.a0_le_spacing]

end TwoRunStep

end WilsonLoop

end CoreLean
