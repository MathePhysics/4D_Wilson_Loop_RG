module

public import CoreLean.WalkExpansionParameters

@[expose] public section

/-!
# Operators with parameters for general coefficients

The bounds of `lem:walk-expansion-parameters` use the parameter `s_ι` of a term only as a number with
`|s_ι| ≤ e^{16κ₁}e^{δd_ω(y, y')/2}` which is nonzero only when the quadruple is admissible on `X(ω(ι))`. This file
restates them for arbitrary coefficients `c_ι` with these two properties (`cterm_blk_le`, `cterm_norm_le`,
`cparam_block_bound_on`), so that they apply to the parameters of the cubes of `π_{n+1}` which meet `X⁺(ω)` of the
remark after `lem:walk-expansion-parameters`.
-/

open Finset
open scoped Classical ENNReal

noncomputable section

namespace CoreLean

namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity ParamWalks

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)

section Coefficients

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}
variable {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
variable {cf : I → ℂ} {κp : ℝ}

/-- A term vanishes at the points of `𝐁` outside the enlarged first cube of its walk, or if its parameter vanishes. -/
lemma cterm_blk_eq_zero (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₂ : κ₂.IsBlockNorm) {Φ : Quad S N} {ι : I}
    (hadm : cf ι ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ) (f : E₁) (y : Bp S)
    (hy : cf ι ≠ 0 → y.1 ∉ enl (ω ι).first.1 ((ω ι).first.2 + 4)) :
    κ₂.blk Φ.U (cf ι • K ι Φ f) y = 0 := by
  rw [hκ₂.smul]
  by_cases h0 : cf ι = 0
  · rw [h0, norm_zero, zero_mul]
  · rw [hK.vanishes_first ι Φ (hadm h0) f y (hy h0), mul_zero]

/-- **The block norms of a term with its parameter**: by `lem:parameter-walks`, `|s_ι| ≤ e^{16κ₁}e^{δd_ω(y,y')/2}`,
against the rate `δ` of (W1), and `d(y, y') ≤ d_ω(y, y')`. -/
lemma cterm_blk_le (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hδ : 0 < δ)
    (hpw : ∀ ι y y', ‖cf ι‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    {Φ : Quad S N} {ι : I} (hadm : cf ι ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ) (f : E₁)
    (y : Bp S) :
    κ₂.blk Φ.U (cf ι • K ι Φ f) y ≤
      Real.exp (16 * κp) * b ι * vectorBlockSpacing S y.1 ^ p *
        ∑ y' ∈ univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
          Real.exp (-(δ / 2 * S.dF y.1 y'.1)) * κ₁.blk Φ.U f y' := by
  have ha : 0 < vectorBlockSpacing S y.1 ^ p := zpow_pos (vectorBlockSpacing_pos S y.1) _
  have hR0 : 0 ≤ Real.exp (16 * κp) * b ι * vectorBlockSpacing S y.1 ^ p *
      ∑ y' ∈ univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
        Real.exp (-(δ / 2 * S.dF y.1 y'.1)) * κ₁.blk Φ.U f y' :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hK.b_nonneg ι)) ha.le)
      (sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hκ₁.nonneg _ _ _))
  by_cases h0 : cf ι = 0
  · rw [hκ₂.smul, h0, norm_zero, zero_mul]; exact hR0
  by_cases hy : y.1 ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)
  swap
  · rw [cterm_blk_eq_zero hK hκ₂ hadm f y fun _ => hy]; exact hR0
  rw [hκ₂.smul]
  have hb := hK.bound ι Φ (hadm h0) f y hy
  set w := cf ι
  -- each term: `|s_ι|e^{-δd_ω} ≤ e^{16κ₁}e^{-δd_ω/2} ≤ e^{16κ₁}e^{-δd/2}`
  have hterm : ∀ y' : Bp S, ‖w‖ * (Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y') ≤
      Real.exp (16 * κp) * (Real.exp (-(δ / 2 * S.dF y.1 y'.1)) * κ₁.blk Φ.U f y') := by
    intro y'
    have hf := hκ₁.nonneg Φ.U f y'
    have hd := dF_le_dist (ω ι) y.1 y'.1
    have h1 : ‖w‖ * Real.exp (-(δ * (ω ι).dist y.1 y'.1)) ≤
        Real.exp (16 * κp) * Real.exp (-(δ / 2 * S.dF y.1 y'.1)) := by
      calc ‖w‖ * Real.exp (-(δ * (ω ι).dist y.1 y'.1))
          ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y.1 y'.1) *
              Real.exp (-(δ * (ω ι).dist y.1 y'.1)) :=
            mul_le_mul_of_nonneg_right (hpw ι y.1 y'.1) (Real.exp_pos _).le
        _ = Real.exp (16 * κp) * Real.exp (-(δ / 2 * (ω ι).dist y.1 y'.1)) := by
            rw [mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (16 * κp) * Real.exp (-(δ / 2 * S.dF y.1 y'.1)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
    calc ‖w‖ * (Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y')
        = (‖w‖ * Real.exp (-(δ * (ω ι).dist y.1 y'.1))) * κ₁.blk Φ.U f y' := by ring
      _ ≤ (Real.exp (16 * κp) * Real.exp (-(δ / 2 * S.dF y.1 y'.1))) * κ₁.blk Φ.U f y' :=
          mul_le_mul_of_nonneg_right h1 hf
      _ = _ := by ring
  calc ‖w‖ * κ₂.blk Φ.U (K ι Φ f) y
      ≤ ‖w‖ * (b ι * vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
            Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y') :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = b ι * vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
            ‖w‖ * (Real.exp (-(δ * (ω ι).dist y.1 y'.1)) * κ₁.blk Φ.U f y') := by
        rw [mul_sum, mul_sum, mul_sum]; refine sum_congr rfl fun _ _ => by ring
    _ ≤ b ι * vectorBlockSpacing S y.1 ^ p *
          ∑ y' ∈ univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
            Real.exp (16 * κp) * (Real.exp (-(δ / 2 * S.dF y.1 y'.1)) * κ₁.blk Φ.U f y') :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun y' _ => hterm y') (mul_nonneg (hK.b_nonneg ι) ha.le)
    _ = _ := by rw [← mul_sum]; ring

/-- The block norms of a term with its parameter, against the full sum of the block norms of the input. -/
lemma cterm_blk_le_full (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hδ : 0 < δ)
    (hpw : ∀ ι y y', ‖cf ι‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    {Φ : Quad S N} {ι : I} (hadm : cf ι ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ) (f : E₁)
    (y : Bp S) :
    κ₂.blk Φ.U (cf ι • K ι Φ f) y ≤
      Real.exp (16 * κp) * b ι * vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, κ₁.blk Φ.U f y' := by
  have ha : 0 < vectorBlockSpacing S y.1 ^ p := zpow_pos (vectorBlockSpacing_pos S y.1) _
  exact (cterm_blk_le hK hκ₁ hκ₂ hδ hpw hadm f y).trans (mul_le_mul_of_nonneg_left
    (wsum_le_sum hκ₁ hδ Φ.U f y (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)))
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hK.b_nonneg ι)) ha.le))

/-- **The norm of a term with its parameter**, with a constant `C` of the domination of the norm by the block
norms at the configuration of the quadruple. -/
lemma cterm_norm_le (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hδ : 0 < δ)
    (hpw : ∀ ι y y', ‖cf ι‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    {Φ : Quad S N} {ι : I} (hadm : cf ι ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ) (f : E₁)
    {C : ℝ} (hC : ∀ g, ‖g‖ ≤ C * ∑ y, κ₂.blk Φ.U g y) :
    ‖cf ι • K ι Φ f‖ ≤
      max C 0 * (Real.exp (16 * κp) * (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) *
        ∑ y' : Bp S, κ₁.blk Φ.U f y') * b ι := by
  set g := cf ι • K ι Φ f
  have hF : 0 ≤ ∑ y' : Bp S, κ₁.blk Φ.U f y' := sum_nonneg fun y' _ => hκ₁.nonneg _ _ _
  have hblk : ∀ y : Bp S, κ₂.blk Φ.U g y ≤
      b ι * (Real.exp (16 * κp) * vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, κ₁.blk Φ.U f y') := by
    intro y
    exact (cterm_blk_le_full hK hκ₁ hκ₂ hδ hpw hadm f y).trans (le_of_eq (by ring))
  have hsum : ∑ y, κ₂.blk Φ.U g y ≤
      (Real.exp (16 * κp) * (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) * ∑ y' : Bp S, κ₁.blk Φ.U f y') * b ι := by
    calc ∑ y, κ₂.blk Φ.U g y
        ≤ ∑ y : Bp S, b ι * (Real.exp (16 * κp) * vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, κ₁.blk Φ.U f y') :=
          sum_le_sum fun y _ => hblk y
      _ = _ := by rw [← mul_sum, ← sum_mul, ← mul_sum]; ring
  have hs0 : 0 ≤ ∑ y, κ₂.blk Φ.U g y := sum_nonneg fun y _ => hκ₂.nonneg _ _ _
  calc ‖g‖ ≤ C * ∑ y, κ₂.blk Φ.U g y := hC g
    _ ≤ max C 0 * ∑ y, κ₂.blk Φ.U g y := mul_le_mul_of_nonneg_right (le_max_left _ _) hs0
    _ ≤ max C 0 * ((Real.exp (16 * κp) * (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) *
          ∑ y' : Bp S, κ₁.blk Φ.U f y') * b ι) := mul_le_mul_of_nonneg_left hsum (le_max_right _ _)
    _ = _ := by ring


/-- **(i) for general coefficients**: at a quadruple admissible on the sets `X(ω(ι))` of the terms with `c_ι ≠ 0`, the
series converges and `Σ_ιc_ιK_ι` has the block bound `(e^{16κ₁}N_𝒟B, p, δ/2)` in every set `X` containing the enlarged
first and last cubes of these walks. -/
theorem cparam_block_bound_on [FiniteDimensional ℂ E₂] (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hκ₁s : κ₁.IsSeminormKind) (hκ₂s : κ₂.IsSeminormKind) (hδ : 0 < δ)
    (hpw : ∀ ι y y', ‖cf ι‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    {Φ : Quad S N} (hadm : ∀ ι, cf ι ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ) {X : Set Fine}
    (hXf : ∀ ι, cf ι ≠ 0 → enl (ω ι).first.1 ((ω ι).first.2 + 4) ⊆ X)
    (hXl : ∀ ι, cf ι ≠ 0 → enl (ω ι).last.1 ((ω ι).last.2 + 4) ⊆ X) :
    (∀ f, Summable fun ι => cf ι • K ι Φ f) ∧
      HasBlockBound κ₁ κ₂ Φ.U ((fun f => ∑' ι, cf ι • K ι Φ f)) X (Real.exp (16 * κp) * countND RW * B) p (δ / 2) := by
  have := FiniteDimensional.completeSpace ℂ E₂
  have hb := b_summable' hK
  have hB := majorant_nonneg hK
  obtain ⟨C, hC⟩ := hκ₂.dominates Φ.U
  have hsum : ∀ f, Summable fun ι => cf ι • K ι Φ f := fun f =>
    Summable.of_norm_bounded (hb.mul_left _) fun ι => cterm_norm_le hK hκ₁ hκ₂ hδ hpw (hadm ι) f hC
  -- the block norms of the terms at a point are summable
  have hblkS : ∀ f (y : Bp S), Summable fun ι => κ₂.blk Φ.U (cf ι • K ι Φ f) y := by
    intro f y
    refine Summable.of_nonneg_of_le (fun ι => hκ₂.nonneg _ _ _) (fun ι => ?_)
      (hb.mul_left (Real.exp (16 * κp) * vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, κ₁.blk Φ.U f y'))
    exact (cterm_blk_le_full hK hκ₁ hκ₂ hδ hpw (hadm ι) f y).trans (le_of_eq (by ring))
  refine ⟨hsum, ?_, ?_, ?_⟩
  · -- `K(s)f` depends on `f` on `X` only
    intro f
    refine tsum_congr fun ι => ?_
    by_cases h0 : cf ι = 0
    · rw [h0, zero_smul, zero_smul]
    · have hsub : enl (ω ι).last.1 ((ω ι).last.2 + 4) ⊆ X := hXl ι h0
      rw [hK.reads_last ι Φ (hadm ι h0) f, hK.reads_last ι Φ (hadm ι h0) (κ₁.rest X f),
        hκ₁s.rest_rest _ _ f hsub]
  · -- `[K(s)f]_y = 0` off `X`
    intro f y hy
    have hz : ∀ ι, κ₂.blk Φ.U (cf ι • K ι Φ f) y = 0 := fun ι =>
      cterm_blk_eq_zero hK hκ₂ (hadm ι) f y fun h0 hy' =>
        hy (hXf ι h0 hy')
    refine le_antisymm ?_ (hκ₂.nonneg _ _ _)
    calc κ₂.blk Φ.U ((∑' ι, cf ι • K ι Φ f)) y
        ≤ ∑' ι, κ₂.blk Φ.U (cf ι • K ι Φ f) y :=
          blk_tsum_le hκ₂ hκ₂s Φ.U y (hsum f) (hblkS f y)
      _ = 0 := by simp only [hz, tsum_zero]
  · -- the block bound at the points of `X`
    intro f y hy
    set R := ∑ y' ∈ univ.filter (fun y' : Bp S => y'.1 ∈ X),
      Real.exp (-(δ / 2 * S.dF y.1 y'.1)) * κ₁.blk Φ.U f y'
    have hR : 0 ≤ R := sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hκ₁.nonneg _ _ _)
    have ha : 0 < vectorBlockSpacing S y.1 ^ p := zpow_pos (vectorBlockSpacing_pos S y.1) _
    set c := Real.exp (16 * κp) * vectorBlockSpacing S y.1 ^ p * R
    have hc : 0 ≤ c := mul_nonneg (mul_nonneg (Real.exp_pos _).le ha.le) hR
    set PK := pointKeys hD (RW := RW) y.1
    have hterm : ∀ ι, κ₂.blk Φ.U (cf ι • K ι Φ f) y ≤
        if (ω ι).key ∈ PK then c * b ι else 0 := by
      intro ι
      by_cases h0 : cf ι = 0
      · rw [cterm_blk_eq_zero hK hκ₂ (hadm ι) f y fun h => absurd h0 h]
        split_ifs
        exacts [mul_nonneg hc (hK.b_nonneg ι), le_rfl]
      by_cases hy1 : y.1 ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)
      · have hk : (ω ι).key ∈ PK :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((ω ι).mem _ (ω ι).first_mem).1, hy1⟩
        simp only [hk, ↓reduceIte]
        have hsub : enl (ω ι).last.1 ((ω ι).last.2 + 4) ⊆ X := hXl ι h0
        have hsR : ∑ y' ∈ univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
            Real.exp (-(δ / 2 * S.dF y.1 y'.1)) * κ₁.blk Φ.U f y' ≤ R :=
          sum_le_sum_of_subset_of_nonneg (fun y' hy' => by
              simp only [mem_filter, mem_univ, true_and] at hy' ⊢; exact hsub hy')
            fun y' _ _ => mul_nonneg (Real.exp_pos _).le (hκ₁.nonneg _ _ _)
        refine (cterm_blk_le hK hκ₁ hκ₂ hδ hpw (hadm ι) f y).trans ?_
        calc Real.exp (16 * κp) * b ι * vectorBlockSpacing S y.1 ^ p *
              ∑ y' ∈ univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
                Real.exp (-(δ / 2 * S.dF y.1 y'.1)) * κ₁.blk Φ.U f y'
            ≤ Real.exp (16 * κp) * b ι * vectorBlockSpacing S y.1 ^ p * R :=
              mul_le_mul_of_nonneg_left hsR
                (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hK.b_nonneg ι)) ha.le)
          _ = c * b ι := by ring
      · rw [cterm_blk_eq_zero hK hκ₂ (hadm ι) f y fun _ => hy1]
        split_ifs
        exacts [mul_nonneg hc (hK.b_nonneg ι), le_rfl]
    have hind : Summable fun ι => if (ω ι).key ∈ PK then b ι else 0 :=
      Summable.of_nonneg_of_le (fun ι => by split_ifs; exacts [hK.b_nonneg _, le_rfl])
        (fun ι => by split_ifs; exacts [le_rfl, hK.b_nonneg _]) hb
    have hindle : ∑' ι, (if (ω ι).key ∈ PK then b ι else 0) ≤ countND RW * B := by
      refine hind.tsum_le_of_sum_le fun u => ?_
      rw [← Finset.sum_filter]
      exact sum_point_le' hK hsep hB y.1 _ fun ι hι => (Finset.mem_filter.mp hι).2
    have hcongr : (fun ι => if (ω ι).key ∈ PK then c * b ι else 0) =
        fun ι => c * (if (ω ι).key ∈ PK then b ι else 0) := by
      funext ι; split_ifs <;> simp
    calc κ₂.blk Φ.U ((∑' ι, cf ι • K ι Φ f)) y
        ≤ ∑' ι, κ₂.blk Φ.U (cf ι • K ι Φ f) y :=
          blk_tsum_le hκ₂ hκ₂s Φ.U y (hsum f) (hblkS f y)
      _ ≤ ∑' ι, (if (ω ι).key ∈ PK then c * b ι else 0) := by
          refine (hblkS f y).tsum_le_tsum hterm ?_
          rw [hcongr]; exact hind.mul_left c
      _ = c * ∑' ι, (if (ω ι).key ∈ PK then b ι else 0) := by rw [hcongr, tsum_mul_left]
      _ ≤ c * (countND RW * B) := mul_le_mul_of_nonneg_left hindle hc
      _ = Real.exp (16 * κp) * countND RW * B * vectorBlockSpacing S y.1 ^ p * R := by ring


/-- **The coefficient** `∏_{c ∈ F(ω)} s(c)` of a walk, for a finite set `F(ω)` of cells. -/
def cellParam (F : RWalk hD RW → Finset Torus) (s : Torus → ℂ) (ω₀ : RWalk hD RW) : ℂ := ∏ c ∈ F ω₀, s c

lemma cellParam_ne_zero {F : RWalk hD RW → Finset Torus} {s : Torus → ℂ} {ω₀ : RWalk hD RW}
    (h : cellParam F s ω₀ ≠ 0) {c : Torus} (hc : c ∈ F ω₀) : s c ≠ 0 := fun h0 => h (prod_eq_zero hc h0)

lemma cellParam_one (F : RWalk hD RW → Finset Torus) (ω₀ : RWalk hD RW) : cellParam F (fun _ => 1) ω₀ = 1 :=
  prod_const_one

/-- The coefficient is a polynomial, hence analytic, in `w` along `t + τw`. -/
lemma cellParam_analyticAt {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (F : RWalk hD RW → Finset Torus)
    (σ : Finset Torus) (t : σ → ℂ) (τ : W →L[ℂ] (σ → ℂ)) (ω₀ : RWalk hD RW) (w₀ : W) :
    AnalyticAt ℂ (fun w => cellParam F (extendParam σ (t + τ w)) ω₀) w₀ :=
  Finset.analyticAt_fun_prod _ fun c _ => extendParam_analyticAt σ t τ c w₀

/-- **(ii) The holomorphy**: `K(s)f` is holomorphic in `(s(Δ))_{Δ ∈ σ}` with `|s(Δ)| < e^{κ₁}` and in the
`𝔤^c`-valued entries `(A', K, ψ, p)` of the admissible quadruples on `Y(σ)` at a fixed gauge field, along every family
`w ↦ (t + τw, v + φw)`. On a ball about `0` the quadruples stay admissible (the local domains are open, and there are
finitely many conditions), the parameters stay below `e^{κ₁}`, and the block norms of the input stay below their
values at `0` plus `1` (they are continuous along the moves, F591); the bound `term_norm_le'`, with the constant of the
domination which does not depend on the configuration, is then uniform on the ball, and the series is analytic
(`analyticAt_tsum`). -/
theorem cparam_holo [FiniteDimensional ℂ E₂] (F : RWalk hD RW → Finset Torus)
    (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hκ₁s : κ₁.IsSeminormKind) (hκ₂s : κ₂.IsSeminormKind) (hδ : 0 < δ) (hloc : IsLocalDomains G 𝔔)
    (hpwG : ∀ s : Torus → ℂ, (∀ c, ‖s c‖ ≤ Real.exp κp) → ∀ ι y y',
      ‖cellParam F s (ω ι)‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    (σ : Finset Torus) {Y : Set Fine} (hXσ : ∀ ι, (∀ c ∈ F (ω ι), c ∈ σ) → (ω ι).X ⊆ Y) (U : Config N (SequenceAverages.N0 S)) (t : σ → ℂ)
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) (f : E₁)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (τ : W →L[ℂ] (σ → ℂ))
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (ht : ∀ c, ‖t c‖ < Real.exp κp) (hv : ∀ w, LieCQuad G (v + φ w))
    (hadm : Admissible hD RW 𝔔 Y (Quad.move U v)) :
    AnalyticAt ℂ (fun w => ∑' ι, cellParam F (extendParam σ (t + τ w)) (ω ι) • K ι (Quad.move U (v + φ w)) f) 0 := by
  have := FiniteDimensional.completeSpace ℂ E₂
  have hφ0 : v + φ 0 = v := by rw [map_zero, add_zero]
  have hcv : Continuous fun w : W => v + φ w := continuous_const.add φ.continuous
  -- (1) admissibility near `0`: finitely many open conditions
  have hE1 : ∀ᶠ w in nhds (0 : W), Admissible hD RW 𝔔 Y (Quad.move U (v + φ w)) := by
    have hall : ∀ k : Cube S hM hR × Fin (RW + 1), ∀ᶠ w in nhds (0 : W),
        (toDomainsDirichlet S hM hR hD).InD k.1 → enl k.1 ((k.2 : ℕ) + 9) ⊆ Y →
          Quad.move U (v + φ w) ∈ 𝔔 k.1 (k.2 : ℕ) := by
      intro k
      by_cases hk : (toDomainsDirichlet S hM hR hD).InD k.1 ∧ enl k.1 ((k.2 : ℕ) + 9) ⊆ Y
      · have hv0 : LieCQuad G v := by have := hv 0; rwa [hφ0] at this
        have h0 := hloc.2 k.1 k.2 U v hv0 (hadm k.1 k.2 hk.1 (Nat.le_of_lt_succ k.2.2) hk.2)
        have ht' : Filter.Tendsto (fun w : W => v + φ w) (nhds 0) (nhds v) := by
          have := hcv.tendsto 0; rwa [hφ0] at this
        filter_upwards [ht'.eventually h0] with w hw _ _ using hw (hv w)
      · exact Filter.Eventually.of_forall fun w h1 h2 => absurd ⟨h1, h2⟩ hk
    filter_upwards [Filter.eventually_all.mpr hall] with w hw q r hq hr hsub
    exact hw (q, ⟨r, Nat.lt_succ_of_le hr⟩) hq hsub
  -- (2) the parameters stay below `e^{κ₁}` near `0`
  have hE2 : ∀ᶠ w in nhds (0 : W), ∀ c, ‖extendParam σ (t + τ w) c‖ ≤ Real.exp κp := by
    have hall : ∀ c : σ, ∀ᶠ w in nhds (0 : W), ‖t c + τ w c‖ < Real.exp κp := by
      intro c
      have hct : Continuous fun w : W => ‖t c + τ w c‖ :=
        (continuous_const.add ((continuous_apply c).comp τ.continuous)).norm
      have h0 : ‖t c + τ 0 c‖ = ‖t c‖ := by simp
      exact (hct.tendsto 0).eventually_lt_const (by rw [h0]; exact ht c)
    filter_upwards [Filter.eventually_all.mpr hall] with w hw c
    by_cases h : c ∈ σ
    · have e : extendParam σ (t + τ w) c = t ⟨c, h⟩ + τ w ⟨c, h⟩ := by simp [extendParam, h]
      rw [e]; exact (hw ⟨c, h⟩).le
    · have e : extendParam σ (t + τ w) c = 0 := by simp [extendParam, h]
      rw [e, norm_zero]; exact (Real.exp_pos _).le
  -- (3) the block norms of the input stay below their values at `0` plus `1`
  set F0 : Bp S → ℝ := fun y' => κ₁.blk (Quad.move U v).U f y'
  have hE3 : ∀ᶠ w in nhds (0 : W), ∀ y' : Bp S, κ₁.blk (Quad.move U (v + φ w)).U f y' < F0 y' + 1 := by
    refine Filter.eventually_all.mpr fun y' => ?_
    have hg : Continuous fun w : W => ((SequenceAverages.a0 S : ℝ) : ℂ) • (v + φ w).1 :=
      Continuous.const_smul (continuous_fst.comp hcv : Continuous fun w : W => (v + φ w).1)
        (((SequenceAverages.a0 S : ℝ) : ℂ))
    have hct : Continuous fun w : W => κ₁.blk (Quad.move U (v + φ w)).U f y' :=
      (hκ₁s.cont_move U f y').comp hg
    have h0 : κ₁.blk (Quad.move U (v + φ 0)).U f y' = F0 y' := by rw [hφ0]
    exact (hct.tendsto 0).eventually_lt_const (by rw [h0]; linarith)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp ((hE1.and hE2).and hE3)
  obtain ⟨C, hC⟩ := hκ₂s.dom
  refine AnalyticSeries.analyticAt_tsum (M := fun ι => max C 0 * (Real.exp (16 * κp) *
      (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) * ∑ y' : Bp S, (F0 y' + 1)) * b ι) hR
    (fun ι w₀ hw₀ => ?_) (fun ι w hw => ?_) ((b_summable' hK).mul_left _)
  · -- each term is analytic on the ball
    by_cases hall : ∀ c ∈ F (ω ι), c ∈ σ
    · have hX := hXσ ι hall
      have hA := ((hball w₀ hw₀).1.1).mono hX
      have hv' : ∀ w', LieCQuad G ((v + φ w₀) + φ w') := fun w' => by
        rw [add_assoc, ← map_add]; exact hv _
      have hKa := hK.holo ι U (v + φ w₀) φ hv' hA
      have hshift : AnalyticAt ℂ (fun w => K ι (Quad.move U (v + φ w))) w₀ := by
        have hsub : AnalyticAt ℂ (fun w : W => w - w₀) w₀ := analyticAt_id.sub analyticAt_const
        refine (hKa.comp_of_eq hsub (by simp)).congr (Filter.Eventually.of_forall fun w => ?_)
        simp only [Function.comp_apply, map_sub, add_add_sub_cancel]
      exact (cellParam_analyticAt F σ t τ (ω ι) w₀).smul
        (((ContinuousLinearMap.apply ℂ E₂ f).analyticAt _).comp hshift)
    · push Not at hall
      obtain ⟨c, hc, hcσ⟩ := hall
      have hz : ∀ w, cellParam F (extendParam σ (t + τ w)) (ω ι) = 0 := fun w =>
        prod_eq_zero hc (by simp [extendParam, hcσ])
      simp only [hz, zero_smul]
      exact analyticAt_const
  · -- the uniform bound on the ball
    obtain ⟨⟨h1, h2⟩, h3⟩ := hball w hw
    have hadmι : cellParam F (extendParam σ (t + τ w)) (ω ι) ≠ 0 →
        Admissible hD RW 𝔔 (ω ι).X (Quad.move U (v + φ w)) := fun h0 =>
      h1.mono (hXσ ι fun c hc => by
        by_contra hcσ
        exact cellParam_ne_zero h0 hc (by simp [extendParam, hcσ]))
    refine (cterm_norm_le hK hκ₁ hκ₂ hδ (hpwG _ h2) hadmι f (hC _)).trans ?_
    have hA0 : 0 ≤ Real.exp (16 * κp) * ∑ y : Bp S, vectorBlockSpacing S y.1 ^ p :=
      mul_nonneg (Real.exp_pos _).le (sum_nonneg fun y _ => (zpow_pos (vectorBlockSpacing_pos S y.1) _).le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum fun y' _ => (h3 y').le) hA0) (le_max_right _ _)) (hK.b_nonneg ι)


/-- **(ii) The covariance for general coefficients**: termwise by (W2), the action of a gauge transformation on the
outputs being a continuous linear map, which commutes with the convergent series. -/
theorem cparam_covariant [FiniteDimensional ℂ E₂] (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hκ₁s : κ₁.IsSeminormKind) (hκ₂s : κ₂.IsSeminormKind) (hδ : 0 < δ) {cf : I → ℂ}
    (hpw : ∀ ι y y', ‖cf ι‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    {Y : Set Fine} (hX : ∀ ι, cf ι ≠ 0 → (ω ι).X ⊆ Y) {Φ : Quad S N} (hΦ : Admissible hD RW 𝔔 Y Φ)
    (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.complexified)
    (hΦu : Admissible hD RW 𝔔 Y (Φ.gauge u)) (f : E₁) :
    ∑' ι, cf ι • K ι (Φ.gauge u) (κ₁.act u f) = κ₂.act u (∑' ι, cf ι • K ι Φ f) := by
  obtain ⟨T, hT⟩ := hκ₂s.act_clm u
  have hsum := (cparam_block_bound_on hsep hK hκ₁ hκ₂ hκ₁s hκ₂s hδ hpw (fun ι h => hΦ.mono (hX ι h))
    (X := Y) (fun ι h => (enl4_sub_X (ω ι) (ω ι).first_mem).trans (hX ι h))
    (fun ι h => (enl4_sub_X (ω ι) (ω ι).last_mem).trans (hX ι h))).1 f
  rw [hT, T.map_tsum hsum]
  refine tsum_congr fun ι => ?_
  by_cases h0 : cf ι = 0
  · rw [h0, zero_smul, zero_smul, map_zero]
  · rw [map_smul, hK.covariant ι Φ u hu (hΦ.mono (hX ι h0)) (hΦu.mono (hX ι h0)) f, hT]

end Coefficients

end WalkFamilies

end CoreLean
