module

public import CoreLean.WalkParameterBridge
public import CoreLean.WalkProductII
public import CoreLean.AnalyticSeries

@[expose] public section

/-!
# `lem:walk-expansion-parameters`: an operator with parameters

BALABAN_CORE.tex, l. 9741. For a family of walk terms `(K_ι)` with the constants `(B, p, δ)` and parameters `s` with
`|s(Δ)| ≤ e^{κ₁}` on `σ₀`, `δM ≥ 2¹⁴κ₁`, the operator `K(s) = Σ_ι s_ιK_ι`:

* the cells of `π_n` which meet a walk (`meetCells`), the parameter as a finite product (`walkParam_eq_prod`), and the
  inclusion `X(ω) ⊆ Y(σ)` when these cells lie in `σ` or in the centre (`X_sub_YSigma`);
* the bounds of one term `s_ιK_ι` at a quadruple admissible on its walk when `s_ι ≠ 0`: the block norms
  (`term_blk_le`, `lem:parameter-walks` against the rate of (W1), `d ≤ d_ω`), and the norm (`term_norm_le'`), with the
  constant of the domination of the norm by the block norms;
* (i) the series converges, `[K(s)f]_y ≤ Σ_ι[s_ιK_ιf]_y` (each block norm a continuous seminorm), and the block bound
  `(e^{16κ₁}N_𝒟B, p, δ/2)` in `Y` from (W3) at the at most `N_𝒟` pairs `(□, r)` with `y ∈ □̃^{r+4}`
  (`param_block_bound`).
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

/-! ### The cells of `π_n` which meet a walk -/

/-- The cells `Δ ∈ σ₀` which meet `X(ω)`, the factors of `s_ω`. -/
def meetCells (m n : ℕ) (Yc : Set Torus) (ω : RWalk hD RW) : Set Torus :=
  {c | c ∈ paramCubes (S := S) m n Yc ∧ ∃ x ∈ ω.X, S.ef x ∈ cell (piSide (S := S) m n) c}

/-- The lattice of the centres of the cells of `π_n` is finite when `Ma_n` divides the side of the torus. -/
lemma lat_piSide_finite {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) :
    (Lat (ellT S.L S.mT) (piSide (S := S) m n)).Finite := by
  have hK : 0 < 2 * S.L ^ (S.mT + S.k - (m + n)) := by have := S.Lpos; positivity
  exact lat_finite hK (RetainedSmallField.ellT_eq_gridSide S hmn)

lemma meetCells_finite {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) (Yc : Set Torus) (ω : RWalk hD RW) :
    (meetCells m n Yc ω).Finite :=
  (lat_piSide_finite hmn).subset fun _ hc => hc.1.1

/-- The parameter of a walk as a product over the finite set of its cells. -/
lemma walkParam_eq_prod {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) (Yc : Set Torus) (s : Torus → ℂ)
    (ω : RWalk hD RW) :
    walkParam (S := S) m n Yc s ω = ∏ c ∈ (meetCells_finite hmn Yc ω).toFinset, s c :=
  finprod_mem_eq_finite_toFinset_prod s (meetCells_finite hmn Yc ω)

/-- A parameter `s_ω ≠ 0` has `s(Δ) ≠ 0` at every cell `Δ` of `ω`. -/
lemma ne_zero_of_walkParam {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) {Yc : Set Torus} {s : Torus → ℂ}
    {ω : RWalk hD RW} (h : walkParam (S := S) m n Yc s ω ≠ 0) {c : Torus} (hc : c ∈ meetCells m n Yc ω) : s c ≠ 0 := by
  intro h0
  rw [walkParam_eq_prod hmn] at h
  exact h (prod_eq_zero ((Set.Finite.mem_toFinset _).mpr hc) h0)

/-- **`X(ω) ⊆ Y(σ)`** when the cells of `σ₀` which meet `X(ω)` belong to `σ`: a site of `X(ω)` lies in a cell of
`π_n`, which is contained in the centre or is a cell of `σ₀`. -/
lemma X_sub_YSigma {m n : ℕ} {Yc : Set Torus} {σ : Finset Torus} (hpos : 0 < piSide (S := S) m n)
    (ω : RWalk hD RW) (h : ∀ c ∈ meetCells m n Yc ω, c ∈ σ) : ω.X ⊆ YSigma (S := S) m n Yc σ := by
  intro x hx
  obtain ⟨c, hcL, hxc⟩ := cells_cover hpos (S.ef x)
  by_cases hY : cell (piSide (S := S) m n) c ⊆ Yc
  · exact Or.inl (hY hxc)
  · exact Or.inr (Set.mem_biUnion (h c ⟨⟨hcL, hY⟩, x, hx, hxc⟩) hxc)

/-- **A term with a nonvanishing parameter lies in `Y(σ)`** if `s` vanishes on `σ₀ \ σ`. -/
lemma X_sub_YSigma_of_ne {m n : ℕ} (hmn : m + n ≤ S.mT + S.k) {Yc : Set Torus} {σ : Finset Torus}
    (hpos : 0 < piSide (S := S) m n) {s : Torus → ℂ} (hs : ∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → s c = 0)
    (ω : RWalk hD RW) (h : walkParam (S := S) m n Yc s ω ≠ 0) : ω.X ⊆ YSigma (S := S) m n Yc σ :=
  X_sub_YSigma hpos ω fun c hc => by
    by_contra hcσ
    exact ne_zero_of_walkParam hmn h hc (hs c hc.1 hcσ)

/-- The enlargement `□̃^{r+4}` of a cube `(□, r)` of a walk lies in `X(ω)`. -/
lemma enl4_sub_X (ω : RWalk hD RW) {c : Cube S hM hR × ℕ} (hc : c ∈ ω.cubes) : enl c.1 (c.2 + 4) ⊆ ω.X :=
  fun _ hx => Set.mem_iUnion₂.2 ⟨c, hc, tcube_mono S c.1.1 _ (by omega) hx⟩

/-! ### The bounds of one term -/

section Terms

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}
variable {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}

/-- The sum of `b_ι` over finitely many indices whose walks begin at pairs `(□, r)` with `x ∈ □̃^{r+4}` is at most
`N_𝒟B`, by (W3) at each of these pairs. -/
lemma sum_point_le' (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hB : 0 ≤ B) (x : Fine) (T : Finset I) (hT : ∀ ι ∈ T, (ω ι).key ∈ pointKeys hD x) :
    ∑ ι ∈ T, b ι ≤ countND RW * B := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ι => (ω ι).key) (t := pointKeys hD x) hT]
  have hBk : ∀ k : Cube S hM hR × Fin (RW + 1), ∑ ι ∈ T with (ω ι).key = k, b ι ≤ B := by
    intro k
    refine hK.majorant k.1 k.2 _ fun ι hι => ?_
    have hk := (Finset.mem_filter.mp hι).2
    simp only [RWalk.key] at hk
    rw [← hk]
  calc ∑ k ∈ pointKeys hD x, ∑ ι ∈ T with (ω ι).key = k, b ι ≤ ∑ _k ∈ pointKeys hD x, B :=
        Finset.sum_le_sum fun k _ => hBk k
    _ = (pointKeys hD x).card * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ countND RW * B := mul_le_mul_of_nonneg_right (card_pointKeys_le hsep x) hB

/-- `B ≥ 0`, by (W3) for the empty set of indices. -/
lemma majorant_nonneg (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) : 0 ≤ B := by
  have h := hK.majorant ⟨0, fun _ => 0⟩ 0 ∅ (by simp)
  simpa using h

lemma b_summable' (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) : Summable b :=
  summable_of_sum_le hK.b_nonneg fun u => sum_b_le hK u

variable {m n : ℕ} {Yc : Set (Tor (ellT S.L S.mT))} {s : Tor (ellT S.L S.mT) → ℂ} {κp : ℝ}

/-- A term vanishes at the points of `𝐁` outside the enlarged first cube of its walk, or if its parameter vanishes. -/
lemma term_blk_eq_zero (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₂ : κ₂.IsBlockNorm) {Φ : Quad S N} {ι : I}
    (hadm : walkParam (S := S) m n Yc s (ω ι) ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ) (f : E₁) (y : Bp S)
    (hy : walkParam (S := S) m n Yc s (ω ι) ≠ 0 → y.1 ∉ enl (ω ι).first.1 ((ω ι).first.2 + 4)) :
    κ₂.blk Φ.U (walkParam (S := S) m n Yc s (ω ι) • K ι Φ f) y = 0 := by
  rw [hκ₂.smul]
  by_cases h0 : walkParam (S := S) m n Yc s (ω ι) = 0
  · rw [h0, norm_zero, zero_mul]
  · rw [hK.vanishes_first ι Φ (hadm h0) f y (hy h0), mul_zero]

/-- **The block norms of a term with its parameter**: by `lem:parameter-walks`, `|s_ι| ≤ e^{16κ₁}e^{δd_ω(y,y')/2}`,
against the rate `δ` of (W1), and `d(y, y') ≤ d_ω(y, y')`. -/
lemma term_blk_le (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hδ : 0 < δ)
    (hpw : ∀ ι y y', ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    {Φ : Quad S N} {ι : I} (hadm : walkParam (S := S) m n Yc s (ω ι) ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ) (f : E₁)
    (y : Bp S) :
    κ₂.blk Φ.U (walkParam (S := S) m n Yc s (ω ι) • K ι Φ f) y ≤
      Real.exp (16 * κp) * b ι * vectorBlockSpacing S y.1 ^ p *
        ∑ y' ∈ univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
          Real.exp (-(δ / 2 * S.dF y.1 y'.1)) * κ₁.blk Φ.U f y' := by
  have ha : 0 < vectorBlockSpacing S y.1 ^ p := zpow_pos (vectorBlockSpacing_pos S y.1) _
  have hR0 : 0 ≤ Real.exp (16 * κp) * b ι * vectorBlockSpacing S y.1 ^ p *
      ∑ y' ∈ univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
        Real.exp (-(δ / 2 * S.dF y.1 y'.1)) * κ₁.blk Φ.U f y' :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hK.b_nonneg ι)) ha.le)
      (sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hκ₁.nonneg _ _ _))
  by_cases h0 : walkParam (S := S) m n Yc s (ω ι) = 0
  · rw [hκ₂.smul, h0, norm_zero, zero_mul]; exact hR0
  by_cases hy : y.1 ∈ enl (ω ι).first.1 ((ω ι).first.2 + 4)
  swap
  · rw [term_blk_eq_zero hK hκ₂ hadm f y fun _ => hy]; exact hR0
  rw [hκ₂.smul]
  have hb := hK.bound ι Φ (hadm h0) f y hy
  set w := walkParam (S := S) m n Yc s (ω ι)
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

/-- The weighted sum of the block norms of the input over a set of points is at most their full sum. -/
lemma wsum_le_sum (hκ₁ : κ₁.IsBlockNorm) (hδ : 0 < δ) (U : Config N (SequenceAverages.N0 S)) (f : E₁) (y : Bp S)
    (P : Bp S → Prop) :
    ∑ y' ∈ univ.filter P, Real.exp (-(δ / 2 * S.dF y.1 y'.1)) * κ₁.blk U f y' ≤ ∑ y' : Bp S, κ₁.blk U f y' := by
  calc ∑ y' ∈ univ.filter P, Real.exp (-(δ / 2 * S.dF y.1 y'.1)) * κ₁.blk U f y'
      ≤ ∑ y' ∈ univ.filter P, κ₁.blk U f y' := sum_le_sum fun y' _ => by
        have h1 : Real.exp (-(δ / 2 * S.dF y.1 y'.1)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by have := S.dF_nonneg y.1 y'.1; nlinarith)
        have := hκ₁.nonneg U f y'
        nlinarith
    _ ≤ ∑ y' : Bp S, κ₁.blk U f y' :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun y' _ _ => hκ₁.nonneg U f y'

/-- The block norms of a term with its parameter, against the full sum of the block norms of the input. -/
lemma term_blk_le_full (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hδ : 0 < δ)
    (hpw : ∀ ι y y', ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    {Φ : Quad S N} {ι : I} (hadm : walkParam (S := S) m n Yc s (ω ι) ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ) (f : E₁)
    (y : Bp S) :
    κ₂.blk Φ.U (walkParam (S := S) m n Yc s (ω ι) • K ι Φ f) y ≤
      Real.exp (16 * κp) * b ι * vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, κ₁.blk Φ.U f y' := by
  have ha : 0 < vectorBlockSpacing S y.1 ^ p := zpow_pos (vectorBlockSpacing_pos S y.1) _
  exact (term_blk_le hK hκ₁ hκ₂ hδ hpw hadm f y).trans (mul_le_mul_of_nonneg_left
    (wsum_le_sum hκ₁ hδ Φ.U f y (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)))
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hK.b_nonneg ι)) ha.le))

/-- **The norm of a term with its parameter**, with a constant `C` of the domination of the norm by the block
norms at the configuration of the quadruple. -/
lemma term_norm_le' (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hδ : 0 < δ)
    (hpw : ∀ ι y y', ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    {Φ : Quad S N} {ι : I} (hadm : walkParam (S := S) m n Yc s (ω ι) ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ) (f : E₁)
    {C : ℝ} (hC : ∀ g, ‖g‖ ≤ C * ∑ y, κ₂.blk Φ.U g y) :
    ‖walkParam (S := S) m n Yc s (ω ι) • K ι Φ f‖ ≤
      max C 0 * (Real.exp (16 * κp) * (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) *
        ∑ y' : Bp S, κ₁.blk Φ.U f y') * b ι := by
  set g := walkParam (S := S) m n Yc s (ω ι) • K ι Φ f
  have hF : 0 ≤ ∑ y' : Bp S, κ₁.blk Φ.U f y' := sum_nonneg fun y' _ => hκ₁.nonneg _ _ _
  have hblk : ∀ y : Bp S, κ₂.blk Φ.U g y ≤
      b ι * (Real.exp (16 * κp) * vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, κ₁.blk Φ.U f y') := by
    intro y
    exact (term_blk_le_full hK hκ₁ hκ₂ hδ hpw hadm f y).trans (le_of_eq (by ring))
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

end Terms

/-! ### (i): the convergence and the block bound -/

section PartI

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}
variable {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
variable {m n : ℕ} {Yc : Set (Tor (ellT S.L S.mT))} {s : Tor (ellT S.L S.mT) → ℂ} {κp : ℝ}

/-- **The block norm of a convergent series** is at most the series of the block norms: a continuous seminorm. -/
lemma blk_tsum_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {κ : ObjKind (S := S) E}
    (hκ : κ.IsBlockNorm) (hκs : κ.IsSeminormKind) (U : Config N (SequenceAverages.N0 S)) (y : Bp S) {J : Type*}
    {g : J → E} (hg : Summable g) (hb : Summable fun j => κ.blk U (g j) y) :
    κ.blk U (∑' j, g j) y ≤ ∑' j, κ.blk U (g j) y := by
  have hfin : ∀ t : Finset J, κ.blk U (∑ j ∈ t, g j) y ≤ ∑ j ∈ t, κ.blk U (g j) y := by
    intro t
    induction t using Finset.induction_on with
    | empty => rw [sum_empty, sum_empty, blk_zero hκ]
    | insert j t hj ih =>
      rw [sum_insert hj, sum_insert hj]
      exact (hκs.add_le U _ _ y).trans (add_le_add le_rfl ih)
  have hT : Filter.Tendsto (fun t : Finset J => κ.blk U (∑ j ∈ t, g j) y) Filter.atTop
      (nhds (κ.blk U (∑' j, g j) y)) := ((hκs.cont U y).tendsto _).comp hg.hasSum
  exact le_of_tendsto' hT fun t => (hfin t).trans (hb.sum_le_tsum t fun j _ => hκ.nonneg U _ y)

/-- **(i)** At a quadruple on `Y` at which `K(s)` is defined, the series converges and `K(s)` has the block bound
`(e^{16κ₁}N_𝒟B, p, δ/2)` in `Y`. -/
theorem param_block_bound_on [FiniteDimensional ℂ E₂] (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hκ₁s : κ₁.IsSeminormKind) (hκ₂s : κ₂.IsSeminormKind) (hδ : 0 < δ)
    (hpw : ∀ ι y y', ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    {Y : Set Fine} {Φ : Quad S N} (hdef : ParamDefined (S := S) m n Yc 𝔔 ω s Y Φ) {X : Set Fine}
    (hXf : ∀ ι, walkParam (S := S) m n Yc s (ω ι) ≠ 0 → enl (ω ι).first.1 ((ω ι).first.2 + 4) ⊆ X)
    (hXl : ∀ ι, walkParam (S := S) m n Yc s (ω ι) ≠ 0 → enl (ω ι).last.1 ((ω ι).last.2 + 4) ⊆ X) :
    (∀ f, Summable fun ι => walkParam (S := S) m n Yc s (ω ι) • K ι Φ f) ∧
      HasBlockBound κ₁ κ₂ Φ.U (opParam (S := S) m n Yc ω K s Φ) X (Real.exp (16 * κp) * countND RW * B) p (δ / 2) := by
  have := FiniteDimensional.completeSpace ℂ E₂
  have hadm : ∀ ι, walkParam (S := S) m n Yc s (ω ι) ≠ 0 → Admissible hD RW 𝔔 (ω ι).X Φ := fun ι h =>
    hdef.1.mono (hdef.2 ι h)
  have hb := b_summable' hK
  have hB := majorant_nonneg hK
  obtain ⟨C, hC⟩ := hκ₂.dominates Φ.U
  have hsum : ∀ f, Summable fun ι => walkParam (S := S) m n Yc s (ω ι) • K ι Φ f := fun f =>
    Summable.of_norm_bounded (hb.mul_left _) fun ι => term_norm_le' hK hκ₁ hκ₂ hδ hpw (hadm ι) f hC
  -- the block norms of the terms at a point are summable
  have hblkS : ∀ f (y : Bp S), Summable fun ι => κ₂.blk Φ.U (walkParam (S := S) m n Yc s (ω ι) • K ι Φ f) y := by
    intro f y
    refine Summable.of_nonneg_of_le (fun ι => hκ₂.nonneg _ _ _) (fun ι => ?_)
      (hb.mul_left (Real.exp (16 * κp) * vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, κ₁.blk Φ.U f y'))
    exact (term_blk_le_full hK hκ₁ hκ₂ hδ hpw (hadm ι) f y).trans (le_of_eq (by ring))
  refine ⟨hsum, ?_, ?_, ?_⟩
  · -- `K(s)f` depends on `f` on `X` only
    intro f
    refine tsum_congr fun ι => ?_
    by_cases h0 : walkParam (S := S) m n Yc s (ω ι) = 0
    · rw [h0, zero_smul, zero_smul]
    · have hsub : enl (ω ι).last.1 ((ω ι).last.2 + 4) ⊆ X := hXl ι h0
      rw [hK.reads_last ι Φ (hadm ι h0) f, hK.reads_last ι Φ (hadm ι h0) (κ₁.rest X f),
        hκ₁s.rest_rest _ _ f hsub]
  · -- `[K(s)f]_y = 0` off `X`
    intro f y hy
    have hz : ∀ ι, κ₂.blk Φ.U (walkParam (S := S) m n Yc s (ω ι) • K ι Φ f) y = 0 := fun ι =>
      term_blk_eq_zero hK hκ₂ (hadm ι) f y fun h0 hy' =>
        hy (hXf ι h0 hy')
    refine le_antisymm ?_ (hκ₂.nonneg _ _ _)
    calc κ₂.blk Φ.U (opParam (S := S) m n Yc ω K s Φ f) y
        ≤ ∑' ι, κ₂.blk Φ.U (walkParam (S := S) m n Yc s (ω ι) • K ι Φ f) y :=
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
    have hterm : ∀ ι, κ₂.blk Φ.U (walkParam (S := S) m n Yc s (ω ι) • K ι Φ f) y ≤
        if (ω ι).key ∈ PK then c * b ι else 0 := by
      intro ι
      by_cases h0 : walkParam (S := S) m n Yc s (ω ι) = 0
      · rw [term_blk_eq_zero hK hκ₂ (hadm ι) f y fun h => absurd h0 h]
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
        refine (term_blk_le hK hκ₁ hκ₂ hδ hpw (hadm ι) f y).trans ?_
        calc Real.exp (16 * κp) * b ι * vectorBlockSpacing S y.1 ^ p *
              ∑ y' ∈ univ.filter (fun y' : Bp S => y'.1 ∈ enl (ω ι).last.1 ((ω ι).last.2 + 4)),
                Real.exp (-(δ / 2 * S.dF y.1 y'.1)) * κ₁.blk Φ.U f y'
            ≤ Real.exp (16 * κp) * b ι * vectorBlockSpacing S y.1 ^ p * R :=
              mul_le_mul_of_nonneg_left hsR
                (mul_nonneg (mul_nonneg (Real.exp_pos _).le (hK.b_nonneg ι)) ha.le)
          _ = c * b ι := by ring
      · rw [term_blk_eq_zero hK hκ₂ (hadm ι) f y fun _ => hy1]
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
    calc κ₂.blk Φ.U (opParam (S := S) m n Yc ω K s Φ f) y
        ≤ ∑' ι, κ₂.blk Φ.U (walkParam (S := S) m n Yc s (ω ι) • K ι Φ f) y :=
          blk_tsum_le hκ₂ hκ₂s Φ.U y (hsum f) (hblkS f y)
      _ ≤ ∑' ι, (if (ω ι).key ∈ PK then c * b ι else 0) := by
          refine (hblkS f y).tsum_le_tsum hterm ?_
          rw [hcongr]; exact hind.mul_left c
      _ = c * ∑' ι, (if (ω ι).key ∈ PK then b ι else 0) := by rw [hcongr, tsum_mul_left]
      _ ≤ c * (countND RW * B) := mul_le_mul_of_nonneg_left hindle hc
      _ = Real.exp (16 * κp) * countND RW * B * vectorBlockSpacing S y.1 ^ p * R := by ring

/-- `lem:walk-expansion-parameters`(i) in `Y`: the block bound in the set on which `K(s)` is defined. -/
theorem param_block_bound [FiniteDimensional ℂ E₂] (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hκ₁s : κ₁.IsSeminormKind) (hκ₂s : κ₂.IsSeminormKind) (hδ : 0 < δ)
    (hpw : ∀ ι y y', ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    {Y : Set Fine} {Φ : Quad S N} (hdef : ParamDefined (S := S) m n Yc 𝔔 ω s Y Φ) :
    (∀ f, Summable fun ι => walkParam (S := S) m n Yc s (ω ι) • K ι Φ f) ∧
      HasBlockBound κ₁ κ₂ Φ.U (opParam (S := S) m n Yc ω K s Φ) Y (Real.exp (16 * κp) * countND RW * B) p (δ / 2) :=
  param_block_bound_on hsep hK hκ₁ hκ₂ hκ₁s hκ₂s hδ hpw hdef
    (fun ι h0 => (enl4_sub_X (ω ι) (ω ι).first_mem).trans (hdef.2 ι h0))
    (fun ι h0 => (enl4_sub_X (ω ι) (ω ι).last_mem).trans (hdef.2 ι h0))

end PartI

/-! ### (ii): the support, the covariance, and the holomorphy -/

section PartII

variable {G : GaugeGroup N} {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
variable {κ₁ : ObjKind (S := S) E₁} {κ₂ : ObjKind (S := S) E₂}
variable {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type*} {ω : I → RWalk hD RW} {b : I → ℝ} {K : I → Quad S N → E₁ →L[ℂ] E₂}
variable {m n : ℕ} {Yc : Set (Tor (ellT S.L S.mT))} {κp : ℝ}

/-- The parameters `extendParam σ t` vanish on `σ₀ \ σ`. -/
lemma extendParam_vanish (σ : Finset Torus) (t : σ → ℂ) :
    ∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → extendParam σ t c = 0 := fun c _ h => by
  simp [extendParam, h]

/-- The parameter of a cell is affine, hence analytic, in `w` along `t + τw`. -/
lemma extendParam_analyticAt {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (σ : Finset Torus)
    (t : σ → ℂ) (τ : W →L[ℂ] (σ → ℂ)) (c : Torus) (w₀ : W) :
    AnalyticAt ℂ (fun w => extendParam σ (t + τ w) c) w₀ := by
  by_cases h : c ∈ σ
  · have e : (fun w => extendParam σ (t + τ w) c) =
        fun w => t ⟨c, h⟩ + (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) ⟨c, h⟩ ∘L τ) w := by
      funext w; simp [extendParam, h]
    rw [e]
    exact analyticAt_const.add
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) ⟨c, h⟩ ∘L τ).analyticAt w₀)
  · have e : (fun w => extendParam σ (t + τ w) c) = fun _ => 0 := by
      funext w; simp [extendParam, h]
    rw [e]
    exact analyticAt_const

/-- The parameter of a walk is a polynomial, hence analytic, in `w` along `t + τw`. -/
lemma walkParam_analyticAt {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hmn : m + n ≤ S.mT + S.k)
    (σ : Finset Torus) (t : σ → ℂ) (τ : W →L[ℂ] (σ → ℂ)) (ω₀ : RWalk hD RW) (w₀ : W) :
    AnalyticAt ℂ (fun w => walkParam (S := S) m n Yc (extendParam σ (t + τ w)) ω₀) w₀ := by
  have e : (fun w => walkParam (S := S) m n Yc (extendParam σ (t + τ w)) ω₀) =
      fun w => ∏ c ∈ (meetCells_finite hmn Yc ω₀).toFinset, extendParam σ (t + τ w) c :=
    funext fun w => walkParam_eq_prod hmn Yc _ ω₀
  rw [e]
  exact Finset.analyticAt_fun_prod _ fun c _ => extendParam_analyticAt σ t τ c w₀

/-- **(ii) The holomorphy**: `K(s)f` is holomorphic in `(s(Δ))_{Δ ∈ σ}` with `|s(Δ)| < e^{κ₁}` and in the
`𝔤^c`-valued entries `(A', K, ψ, p)` of the admissible quadruples on `Y(σ)` at a fixed gauge field, along every family
`w ↦ (t + τw, v + φw)`. On a ball about `0` the quadruples stay admissible (the local domains are open, and there are
finitely many conditions), the parameters stay below `e^{κ₁}`, and the block norms of the input stay below their
values at `0` plus `1` (they are continuous along the moves, F591); the bound `term_norm_le'`, with the constant of the
domination which does not depend on the configuration, is then uniform on the ball, and the series is analytic
(`analyticAt_tsum`). -/
theorem param_holo [FiniteDimensional ℂ E₂] (hmn : m + n ≤ S.mT + S.k) (hpos : 0 < piSide (S := S) m n)
    (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hκ₁s : κ₁.IsSeminormKind) (hκ₂s : κ₂.IsSeminormKind) (hδ : 0 < δ) (hloc : IsLocalDomains G 𝔔)
    (hpwG : ∀ s : Torus → ℂ, (∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κp) → ∀ ι y y',
      ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    (σ : Finset Torus) (U : Config N (SequenceAverages.N0 S)) (t : σ → ℂ)
    (v : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
      Form1 N (SequenceAverages.N0 S)) (f : E₁)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (τ : W →L[ℂ] (σ → ℂ))
    (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
      Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (ht : ∀ c, ‖t c‖ < Real.exp κp) (hv : ∀ w, LieCQuad G (v + φ w))
    (hadm : Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Quad.move U v)) :
    AnalyticAt ℂ (fun w => opParam (S := S) m n Yc ω K (extendParam σ (t + τ w)) (Quad.move U (v + φ w)) f) 0 := by
  have := FiniteDimensional.completeSpace ℂ E₂
  set Yσ := YSigma (S := S) m n Yc σ
  have hφ0 : v + φ 0 = v := by rw [map_zero, add_zero]
  have hcv : Continuous fun w : W => v + φ w := continuous_const.add φ.continuous
  -- (1) admissibility near `0`: finitely many open conditions
  have hE1 : ∀ᶠ w in nhds (0 : W), Admissible hD RW 𝔔 Yσ (Quad.move U (v + φ w)) := by
    have hall : ∀ k : Cube S hM hR × Fin (RW + 1), ∀ᶠ w in nhds (0 : W),
        (toDomainsDirichlet S hM hR hD).InD k.1 → enl k.1 ((k.2 : ℕ) + 9) ⊆ Yσ →
          Quad.move U (v + φ w) ∈ 𝔔 k.1 (k.2 : ℕ) := by
      intro k
      by_cases hk : (toDomainsDirichlet S hM hR hD).InD k.1 ∧ enl k.1 ((k.2 : ℕ) + 9) ⊆ Yσ
      · have hv0 : LieCQuad G v := by have := hv 0; rwa [hφ0] at this
        have h0 := hloc.2 k.1 k.2 U v hv0 (hadm k.1 k.2 hk.1 (Nat.le_of_lt_succ k.2.2) hk.2)
        have ht' : Filter.Tendsto (fun w : W => v + φ w) (nhds 0) (nhds v) := by
          have := hcv.tendsto 0; rwa [hφ0] at this
        filter_upwards [ht'.eventually h0] with w hw _ _ using hw (hv w)
      · exact Filter.Eventually.of_forall fun w h1 h2 => absurd ⟨h1, h2⟩ hk
    filter_upwards [Filter.eventually_all.mpr hall] with w hw q r hq hr hsub
    exact hw (q, ⟨r, Nat.lt_succ_of_le hr⟩) hq hsub
  -- (2) the parameters stay below `e^{κ₁}` near `0`
  have hE2 : ∀ᶠ w in nhds (0 : W), ∀ c ∈ paramCubes (S := S) m n Yc,
      ‖extendParam σ (t + τ w) c‖ ≤ Real.exp κp := by
    have hall : ∀ c : σ, ∀ᶠ w in nhds (0 : W), ‖t c + τ w c‖ < Real.exp κp := by
      intro c
      have hct : Continuous fun w : W => ‖t c + τ w c‖ :=
        (continuous_const.add ((continuous_apply c).comp τ.continuous)).norm
      have h0 : ‖t c + τ 0 c‖ = ‖t c‖ := by simp
      exact (hct.tendsto 0).eventually_lt_const (by rw [h0]; exact ht c)
    filter_upwards [Filter.eventually_all.mpr hall] with w hw c _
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
  show AnalyticAt ℂ (fun w => ∑' ι, walkParam (S := S) m n Yc (extendParam σ (t + τ w)) (ω ι) •
    K ι (Quad.move U (v + φ w)) f) 0
  refine AnalyticSeries.analyticAt_tsum (M := fun ι => max C 0 * (Real.exp (16 * κp) *
      (∑ y : Bp S, vectorBlockSpacing S y.1 ^ p) * ∑ y' : Bp S, (F0 y' + 1)) * b ι) hR
    (fun ι w₀ hw₀ => ?_) (fun ι w hw => ?_) ((b_summable' hK).mul_left _)
  · -- each term is analytic on the ball
    by_cases hall : ∀ c ∈ meetCells m n Yc (ω ι), c ∈ σ
    · have hX := X_sub_YSigma hpos (ω ι) hall
      have hA := ((hball w₀ hw₀).1.1).mono hX
      have hv' : ∀ w', LieCQuad G ((v + φ w₀) + φ w') := fun w' => by
        rw [add_assoc, ← map_add]; exact hv _
      have hKa := hK.holo ι U (v + φ w₀) φ hv' hA
      have hshift : AnalyticAt ℂ (fun w => K ι (Quad.move U (v + φ w))) w₀ := by
        have hsub : AnalyticAt ℂ (fun w : W => w - w₀) w₀ := analyticAt_id.sub analyticAt_const
        refine (hKa.comp_of_eq hsub (by simp)).congr (Filter.Eventually.of_forall fun w => ?_)
        simp only [Function.comp_apply, map_sub, add_add_sub_cancel]
      exact (walkParam_analyticAt hmn σ t τ (ω ι) w₀).smul
        (((ContinuousLinearMap.apply ℂ E₂ f).analyticAt _).comp hshift)
    · push Not at hall
      obtain ⟨c, hc, hcσ⟩ := hall
      have hz : ∀ w, walkParam (S := S) m n Yc (extendParam σ (t + τ w)) (ω ι) = 0 := fun w => by
        rw [walkParam_eq_prod hmn]
        exact prod_eq_zero ((Set.Finite.mem_toFinset _).mpr hc) (by simp [extendParam, hcσ])
      simp only [hz, zero_smul]
      exact analyticAt_const
  · -- the uniform bound on the ball
    obtain ⟨⟨h1, h2⟩, h3⟩ := hball w hw
    have hadmι : walkParam (S := S) m n Yc (extendParam σ (t + τ w)) (ω ι) ≠ 0 →
        Admissible hD RW 𝔔 (ω ι).X (Quad.move U (v + φ w)) := fun h0 =>
      h1.mono (X_sub_YSigma_of_ne hmn hpos (extendParam_vanish σ (t + τ w)) (ω ι) h0)
    refine (term_norm_le' hK hκ₁ hκ₂ hδ (hpwG _ h2) hadmι f (hC _)).trans ?_
    have hA0 : 0 ≤ Real.exp (16 * κp) * ∑ y : Bp S, vectorBlockSpacing S y.1 ^ p :=
      mul_nonneg (Real.exp_pos _).le (sum_nonneg fun y _ => (zpow_pos (vectorBlockSpacing_pos S y.1) _).le)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum fun y' _ => (h3 y').le) hA0) (le_max_right _ _)) (hK.b_nonneg ι)

/-- **(ii) The covariance** of `K(s)` under the complex gauge transformations which map an admissible quadruple on
`Y(σ)` to an admissible one: termwise by (W2), and the action of a gauge transformation on the outputs is a
continuous linear map, which commutes with the convergent series. -/
theorem param_covariant [FiniteDimensional ℂ E₂] (hmn : m + n ≤ S.mT + S.k) (hpos : 0 < piSide (S := S) m n)
    (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R)
    (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) (hκ₁ : κ₁.IsBlockNorm) (hκ₂ : κ₂.IsBlockNorm)
    (hκ₁s : κ₁.IsSeminormKind) (hκ₂s : κ₂.IsSeminormKind) (hδ : 0 < δ) {s : Torus → ℂ}
    (hpw : ∀ ι y y', ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y'))
    {σ : Finset Torus} (hs0 : ∀ c ∈ paramCubes (S := S) m n Yc, c ∉ σ → s c = 0) {Φ : Quad S N}
    (hΦ : Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) Φ) (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ x, u x ∈ G.complexified) (hΦu : Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Φ.gauge u))
    (f : E₁) :
    opParam (S := S) m n Yc ω K s (Φ.gauge u) (κ₁.act u f) = κ₂.act u (opParam (S := S) m n Yc ω K s Φ f) := by
  have hX : ∀ ι, walkParam (S := S) m n Yc s (ω ι) ≠ 0 → (ω ι).X ⊆ YSigma (S := S) m n Yc σ := fun ι h =>
    X_sub_YSigma_of_ne hmn hpos hs0 (ω ι) h
  obtain ⟨T, hT⟩ := hκ₂s.act_clm u
  have hsum := (param_block_bound hsep hK hκ₁ hκ₂ hκ₁s hκ₂s hδ hpw (Y := YSigma (S := S) m n Yc σ)
    ⟨hΦ, hX⟩).1 f
  rw [hT]
  unfold opParam
  rw [T.map_tsum hsum]
  refine tsum_congr fun ι => ?_
  by_cases h0 : walkParam (S := S) m n Yc s (ω ι) = 0
  · rw [h0, zero_smul, zero_smul, map_zero]
  · rw [map_smul, hK.covariant ι Φ u hu (hΦ.mono (hX ι h0)) (hΦu.mono (hX ι h0)) f, hT]

end PartII

/-! ### The lemma -/

/-- **`lem:walk-expansion-parameters`** (core l. 9741). -/
theorem walk_expansion_parameters (G : GaugeGroup N) : WalkExpansionParametersStatement G hD RW := by
  intro hL hsep m n hMw hn hmn Yc E₁ E₂ _ _ _ _ _ _ κ₁ κ₂ hκ₁ hκ₂ hκ₁s hκ₂s 𝔔 hloc B p δ I ω b K hK κp hκp hδ
    hδM good
  have hpwG : ∀ s : Torus → ℂ, (∀ c ∈ paramCubes (S := S) m n Yc, ‖s c‖ ≤ Real.exp κp) → ∀ ι y y',
      ‖walkParam (S := S) m n Yc s (ω ι)‖ ≤ Real.exp (16 * κp) * Real.exp (δ / 2 * (ω ι).dist y y') :=
    fun s hs ι y y' => parameter_walks_T hD (by omega) hMw hn hmn Yc s hκp hδ hδM hs (ω ι) y y'
  have hpos : 0 < piSide (S := S) m n := by
    have := S.Lpos
    exact mul_pos (by positivity) (Lattices.sp_pos (k := S.k) S.Lpos n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (i) one majorant for all the parameters
    intro Y Φ f y
    refine ⟨fun ι => Real.exp (16 * κp) * b ι * vectorBlockSpacing S y.1 ^ p * ∑ y' : Bp S, κ₁.blk Φ.U f y',
      ?_, fun s hs hdef ι => ?_⟩
    · have h := (b_summable' hK).mul_left (Real.exp (16 * κp) * vectorBlockSpacing S y.1 ^ p *
        ∑ y' : Bp S, κ₁.blk Φ.U f y')
      exact h.congr fun ι => by ring
    · exact term_blk_le_full hK hκ₁ hκ₂ hδ (hpwG s hs) (fun h => hdef.1.mono (hdef.2 ι h)) f y
  · -- (i) the convergence and the block bound
    intro s hs Y Φ hdef
    exact param_block_bound hsep hK hκ₁ hκ₂ hκ₁s hκ₂s hδ (hpwG s hs) hdef
  · -- (ii)
    intro σ _ Yσ
    refine ⟨fun s hs hs0 => ⟨fun ι h => X_sub_YSigma_of_ne hmn hpos hs0 (ω ι) h, fun Φ hΦ => ?_⟩, ?_⟩
    · have hdef : ParamDefined (S := S) m n Yc 𝔔 ω s Yσ Φ := ⟨hΦ, fun ι h => X_sub_YSigma_of_ne hmn hpos hs0 (ω ι) h⟩
      have hbb := (param_block_bound hsep hK hκ₁ hκ₂ hκ₁s hκ₂s hδ (hpwG s hs) hdef).2
      exact ⟨hdef, hbb.2.1, hbb.1, fun u hu hΦu f =>
        param_covariant hmn hpos hsep hK hκ₁ hκ₂ hκ₁s hκ₂s hδ (hpwG s hs) hs0 hΦ u hu hΦu f⟩
    · intro U t v f W _ _ τ φ ht hv hadm
      exact param_holo hmn hpos hK hκ₁ hκ₂ hκ₁s hκ₂s hδ hloc hpwG σ U t v f τ φ ht hv hadm
  · -- (iii)
    intro Φ Kop hΦ hexp
    refine ⟨fun s => ⟨hΦ, fun _ _ => Set.subset_univ _⟩, fun f => ?_⟩
    unfold opParam
    have h1 : ∀ ι, walkParam (S := S) m n Yc (fun _ => (1 : ℂ)) (ω ι) = 1 := fun ι => finprod_mem_one _
    simp only [h1, one_smul]
    exact (hexp f).tsum_eq

end WalkFamilies

end CoreLean
