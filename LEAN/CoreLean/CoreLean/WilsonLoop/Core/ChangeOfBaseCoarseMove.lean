module

public import CoreLean.WilsonLoop.Core.ChangeOfBaseForms
import CoreLean.WilsonLoop.Core.ChangeOfBaseDefectSplit
import CoreLean.WilsonLoop.Core.ChangeOfBaseLocalData
import CoreLean.WilsonLoop.Core.FirstRemainderLocal
import CoreLean.WilsonLoop.Core.StraightLiftPerturbation
import CoreLean.WilsonLoop.Core.TwoRunMovedRemainder
import CoreLean.WilsonLoop.Lattice.GaugeTransformMem

/-!
# The averaged links and the coarse move in one local gauge

In the proof of Supplement `lem:change-of-base`(iii) the commutator of the block lattice reads the
averaged links `Ũ = M(U)` and the field `Y_U(A')` of `eq:moved-average-field` at the bonds which
leave and enter a site `y`. In a gauge `u` in which the fine links near the centre of the block of
`y` are near `1`, these averaged links are near `1` and `Y_U(A')` is near the value of `Ad_u A'` at
this centre.

## Main statements

* `norm_gauge_avgM_sub_one_le`: an average of links near `1` in a gauge is near `1` in this gauge.
* `exists_norm_Ad_Qstep_sub_le`: the linear part `Q(U)A`, in such a gauge, is near any matrix which
  is near the values of `Ad_u A` on the two blocks of the bond.
* `ChangeOfBase.Data.exists_norm_firstRemainder_le`: the remainder of `Y_U(A')` at these bonds.
* `ChangeOfBase.exists_norm_coarseMove_sub_le`: both estimates for the data of the change of base.

## Implementation notes

The links are read only between sites within `5L` fine bonds of the centre, and the oscillation of
`Ad_u A'` only within `9h + 4`, `L = 2h + 1`. The oscillation of `Ad_u A'` is a hypothesis.

## References

Supplement `lem:change-of-base`(iii), `eq:pull-back`, `eq:moved-average-field`,
`lem:moved-average`(iii). Core `prop:relative-average`(v)–(vii).
-/

public section

noncomputable section

open scoped Matrix.Norms.L2Operator
open Finset Complex

namespace CoreLean.WilsonLoop

open LatticePaths LatticeKappa Transports BlockHolonomies BlockPaths Blocks RegularAverages
  MultiscaleAverages RelativeAverage SpaceStability AverageHolo RetainedUnit

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### One step of the average in a gauge -/

/-- Links within `ε` of `1` on the bonds of a region extend to a configuration within `ε` of `1`
on every bond. -/
private theorem exists_eq_and_norm_sub_one_le [NeZero n] {X : Finset (Site n)} {V : Config N n}
    {ε : ℝ} (hε : 0 ≤ ε) (hV : ∀ b ∈ bondsIn X, V b.1 b.2 ∈ G.carrier)
    (hb : ∀ b ∈ bondsIn X, ‖(V b.1 b.2 : Mat) - 1‖ ≤ ε) :
    ∃ W : Config N n, (∀ ρ z, z ∈ (X : Set (Site n)) → z + unit n ρ ∈ (X : Set (Site n)) →
      V ρ z = W ρ z) ∧ ∀ ρ z, ‖(W ρ z : Mat) - 1‖ ≤ ε := by
  obtain ⟨W, -, hW, hW₁⟩ := exists_isGField_eqOnBondsIn hV
  refine ⟨W, fun ρ z hz hz' ↦ (hW (ρ, z) (mem_bondsIn.2 ⟨hz, hz'⟩)).symm, fun ρ z ↦ ?_⟩
  by_cases h : (ρ, z) ∈ bondsIn X
  · rw [hW (ρ, z) h]
    exact hb _ h
  · rw [hW₁ (ρ, z) h, Units.val_one, sub_self, norm_zero]
    exact hε

/-- **The average of links near `1` in a gauge** (Core `prop:relative-average`(v), as it is used in
Supplement `lem:change-of-base`(iii)): if the links of `U^u` are within `ε` of `1` in a region
which contains the two blocks of the bond `(y, κ)`, then `u(c_-) M(U)(c) u(c_+)⁻¹` is within
`40 L ε` of `1`. -/
theorem norm_gauge_avgM_sub_one_le [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n) {X : Finset (Site n)}
    {U : Config N n} {u : Site n → GLN} {ε : ℝ} (hε : 0 ≤ ε) (hε₁ : 1024 * Lr h * ε ≤ 1)
    (hU : IsGField G U) (hu : ∀ z, u z ∈ G.carrier)
    (hb : ∀ b ∈ bondsIn X, ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ε) {y : Site n} {κ : Fin 4}
    (h₀ : RegB y h ⊆ X) (h₁ : RegB (cPlus y κ h) h ⊆ X) :
    ‖((u y * avgM U y κ h * (u (cPlus y κ h))⁻¹ : GLN) : Mat) - 1‖ ≤ 40 * (Lr h * ε) := by
  obtain ⟨W, hW, hW₁⟩ := exists_eq_and_norm_sub_one_le hε
    (fun b _ ↦ Config.gauge_mem hU hu b.1 b.2) hb
  rw [← avgM_eq_of_gauge hn hW h₀ h₁]
  exact (norm_avgM_sub_one_le y κ hW₁ hε₁).2

/-- **The linear part of the average in a gauge** (Core `prop:relative-average`(vii), as it is used
in Supplement `lem:change-of-base`(iii)): let the links of `U^u` be within `ε` of `1` in a region
which contains the two blocks of the bond `(y, κ)`, and let `‖A‖ ≤ M`. If the values of `Ad_u A_κ`
on these blocks are within `K` of a matrix `Z`, then `Ad_{u(Ly)} (Q(U)A)_κ(y)` is within
`C ε M + K` of `Z`. -/
theorem exists_norm_Ad_Qstep_sub_le [NeZero N] (G : GaugeGroup N) (h : ℕ) :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ {m k j : ℕ}, j < k → 4 * h + 4 ≤ nn h m k j →
      ∀ {X : Finset (Site (nn h m k j))} {U : Config N (nn h m k j)}
        {u : Site (nn h m k j) → GLN} {A : Form1 N (nn h m k j)} {ε M K : ℝ} {Z : Mat},
      0 ≤ ε → ε ≤ d → IsGField G U → (∀ z, u z ∈ G.carrier) →
      (∀ b ∈ bondsIn X, ‖(U.gauge u b.1 b.2 : Mat) - 1‖ ≤ ε) → (∀ ρ z, ‖A ρ z‖ ≤ M) →
      ∀ {κ : Fin 4} {y : Site (nn h m k (j + 1))}, RegB (up h m k j y) h ⊆ X →
      RegB (cPlus (up h m k j y) κ h) h ⊆ X →
      (∀ x, InBoxB (up h m k j y) h κ x → ‖AdF1 u A κ x - Z‖ ≤ K) →
      ‖Ad (u (up h m k j y)) (Qstep h m k j U A κ y) - Z‖ ≤ C * ε * M + K := by
  obtain ⟨d, C, hd, hC, H⟩ := exists_norm_Qstep_sub_Qstep_one_le N h
  let B : ℝ := 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * 4
  have hB : 0 ≤ B := by positivity
  refine ⟨min d (1 / (B + 1)), C, by positivity, hC, ?_⟩
  intro m k j hj hn X U u A ε M K Z hε hεd hU hu hb hA κ y h₀ h₁ hZ
  have hi (z) : IsU (u z) := G.unitary _ (hu z)
  have hUu : IsGField G (U.gauge u) := Config.gauge_mem hU hu
  have hω : 4096 * Real.sqrt N * (2 * h + 1) ^ 2 * (4 * ε) ≤ 1 := by
    have := (le_div_iff₀ (by positivity)).1 (hεd.trans (min_le_right _ _))
    rw [← mul_assoc]
    change B * ε ≤ 1
    linarith
  have hP : PlaqBoundHS U X (4 * ε) := ChangeOfBase.plaqBoundHS_of_norm_gauge_sub_one_le hi
    fun i z hz hz' ↦ ⟨G.unitary _ (hUu i z), hb (i, z) (mem_bondsIn.2 ⟨hz, hz'⟩)⟩
  obtain ⟨W, hW, hW₁⟩ := exists_eq_and_norm_sub_one_le hε (fun b _ ↦ hUu b.1 b.2) hb
  have hB₁ (ρ z) : ‖AdF1 u A ρ z‖ ≤ M := by
    rw [AdF1, G.opNorm_Ad (hu z)]
    exact hA ρ z
  have e : Qstep h m k j W (AdF1 u A) κ y = Ad (u (up h m k j y)) (Qstep h m k j U A κ y) := by
    rw [Qstep_apply, Qstep_apply]
    exact Qlin_eq_of_gauge (by omega) hU.gauge hi hω hP hW h₀ h₁ fun _ _ _ _ ↦ rfl
  rw [← e]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (Qstep h m k j 1 (AdF1 u A) κ y) _).trans
    (add_le_add (H hn (hεd.trans (min_le_left _ _)) ((norm_nonneg _).trans (hA κ (up h m k j y)))
      hW₁ hB₁ κ y) ?_)
  rw [Qstep_one_apply_sum]
  exact norm_inv_smul_sum_sub_le (by positivity) (by simp [Pts, pow_succ]) fun p hp ↦
    hZ _ (line_mem_box hj y κ p.1 (mem_range.1 (mem_product.1 hp).2))

namespace ChangeOfBase

variable {h m k : ℕ} [NeZero h] [NeZero m] {β c : ℝ}

local notation "Fine" => nn h m (k + 1) 0
local notation "Coarse" => nn h m (k + 1) 1
local notation "liftSite" => up h m (k + 1) 0
local notation "L" => (2 * h + 1 : ℕ)
local notation "af" => Scales.spacing (grid h m (k + 1)) 0
local notation "ac" => Scales.spacing (grid h m k) 0

omit [NeZero h] [NeZero m] in
/-- The boxes read by the remainder at the two bonds at `y` in the direction `ν` lie within `5L`
of the centre of the block of `y`. -/
private theorem boxes_subset_siteBox {y z : Site Coarse} {ν κ : Fin 4} (hκ : ν ≠ κ)
    (hz : dinf (liftSite z) (liftSite y) ≤ L) :
    Set.union (boxR (liftSite z) (loD h) (hiD h ν ν))
      (boxR (cPlus (liftSite z) κ h) (loD h) (hiD h ν ν)) ⊆
      (siteBox (liftSite y) (5 * L) : Set (Site Fine)) := fun x hx ↦ by
  refine mem_siteBox.2 ((dinf_triangle x (liftSite z) _).trans ?_)
  have := dinf_le_of_mem_boxR_union_cPlus hκ hx
  omega

omit [NeZero h] [NeZero m] in
/-- The bonds which leave and enter `y` in the direction `ν` start within `L` of the centre of the
block of `y`. -/
private theorem dinf_liftSite_le {y z : Site Coarse} {ν : Fin 4}
    (hz : z ∈ ({y, y - unit _ ν} : Finset (Site Coarse))) :
    dinf (liftSite z) (liftSite y) ≤ L := by
  refine (dinf_up_le (Nat.succ_pos k) z y).trans (mul_le_of_le_one_right (by omega) ?_)
  obtain rfl | rfl := by simpa only [mem_insert, mem_singleton] using hz
  · exact (dinf_self _).trans_le zero_le_one
  · exact dinf_sub_unit y ν

/-- The block spacing is `L` times the fine spacing. -/
private theorem coarse_spacing_eq : ac = (L : ℝ) * af :=
  (grid_spacing 0).trans ((grid h m (k + 1)).spacing_succ 0)

/-- **The remainder of `Y_U(A')` at the bonds of a site of `S`** (Supplement
`lem:moved-average`(iii), for `lem:change-of-base`(iii)): in the local gauge `u` the links are
within `(a₀/a_j) c` of `1`, and the remainder is at most `C (a₀/a_j) ϱ² / a_j`. -/
theorem Data.exists_norm_firstRemainder_le [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) [NeZero h] {β : ℝ} :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ {c : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c), ∀ y ∈ D.S,
      ∀ u : Site (nn h m (k + 1) 0) → GLN, (∀ x, u x ∈ G.carrier) →
      (∀ b ∈ bondsIn (siteBox (up h m (k + 1) 0 y) (5 * (2 * h + 1))),
        ‖(D.U.gauge u b.1 b.2 : Mat) - 1‖ ≤
          (grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1) * c) →
      ∀ ν, ∀ z ∈ ({y, y - unit _ ν} : Finset (Site (nn h m (k + 1) 1))),
        ‖firstRemainder (h := h) (m := m) (k := k) D.U ((grid h m (k + 1)).spacing 0) D.A ν z‖ ≤
          C * ((grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1)) *
            (D.ρ ^ 2 / (grid h m (k + 1)).spacing (D.j + 1)) := by
  obtain ⟨d, C, hd, hC, H⟩ := exists_norm_grad_firstRemainder_le G hG h (NeZero.pos h)
  refine ⟨d / 4, C, by positivity, hC, ?_⟩
  intro c hc hcd m k _ D y hy u hu hb ν z hz
  set a := (grid h m (k + 1)).spacing 0
  set a₀ := (grid h m k).spacing 0
  set t := (grid h m (k + 1)).spacing (D.j + 1)
  obtain ⟨κ, hκ⟩ := exists_ne ν
  have hbox := boxes_subset_siteBox hκ.symm (dinf_liftSite_le hz)
  have hX : (siteBox (up h m (k + 1) 0 y) (5 * (2 * h + 1)) :
      Set (Site (nn h m (k + 1) 0))) ⊆ D.X := fun x hx ↦
    Data.mem_X_of_dinf_le (D.mem_nbhd hy) (mem_siteBox.1 hx)
  have ha : 0 < a := (grid h m (k + 1)).spacing_pos 0
  have ht : 0 < t := (grid h m (k + 1)).spacing_pos (D.j + 1)
  have hat : ((2 * h + 1 : ℕ) : ℝ) * a ≤ t :=
    ((grid h m (k + 1)).spacing_succ 0).symm.trans_le
      ((grid h m (k + 1)).spacing_monotone (by omega))
  have hsmall : a / t * D.ρ ≤ d :=
    (mul_le_of_le_one_left D.ρ_nonneg ((div_le_one ht).2
      ((grid h m (k + 1)).spacing_monotone (Nat.zero_le _)))).trans
      (D.ρ_le.trans (by linarith))
  have hP : PlaqBoundHS D.U (siteBox (up h m (k + 1) 0 y) (5 * (2 * h + 1))) (4 * (a₀ / t * c)) :=
    plaqBoundHS_of_norm_gauge_sub_one_le (fun x ↦ G.unitary _ (hu x)) fun i x hx hx' ↦
      ⟨G.unitary _ (Config.gauge_mem D.gauge hu i x), hb (i, x) (mem_bondsIn.2 ⟨hx, hx'⟩)⟩
  have hω : 4 * (a₀ / t * c) ≤ d * (((2 * h + 1 : ℕ) : ℝ) * a / t) := by
    rw [← coarse_spacing_eq]
    have := div_pos ((grid h m k).spacing_pos 0) ht
    nlinarith
  have key := (H (by have := NeZero.pos m; omega) D.U D.gauge a t D.ρ _ ha hat
    D.ρ_nonneg hsmall hω D.A ν κ z (hP.mono hbox le_rfl)
    (fun i x _ _ ↦ (mul_le_mul_of_nonneg_left (Form1.norm_apply_le D.A i x) ht.le).trans D.move)
    (fun i x hx ↦ D.grad κ i x (hx.mono (hbox.trans hX)).swap)).2.1
  rw [← coarse_spacing_eq, ← le_div_iff₀' ht] at key
  refine key.trans ?_
  rw [mul_div_assoc]
  have hL : (((2 * h + 1 : ℕ) : ℝ)⁻¹) ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos (2 * h)))
  have hq : 0 ≤ a₀ / t := (div_pos ((grid h m k).spacing_pos 0) ht).le
  gcongr
  exact mul_le_of_le_one_right hC hL

/-- **The averaged links and the coarse move in one local gauge** (Supplement
`lem:change-of-base`(iii)). Let `u` be a gauge in which the fine links within `5L` of the centre
`o = Ly` are within `(a₀/a_j) c` of `1`. For both bonds of a direction `ν` at `y ∈ S`, the one
which leaves `y` and the one which enters it, the averaged link `M(U)` is within `C a₀/a_j` of `1`
in the gauge `u` of the centres, and `Ad_u Y_U(A')` is within `C (a₀/a_j)^β' ϱ/a_j` of
`(Ad_u A')_ν(o)`. The rate `β' ≤ 1` is free: it need not be the Hölder exponent `β` of the data.
The oscillation of `Ad_u A'` within `9h + 4` of `o`, at the same rate, is assumed here. For
`β' = 1`, which is the rate `a₀/a_j` of the source, `Data.norm_adF1_sub_centre_le` proves it from
the bounds of `A'` and `∇_U A'`; `Data.norm_adFields_sub_centre_le` has the rate `β' = β`. -/
theorem exists_norm_coarseMove_sub_le [NeZero N] (G : GaugeGroup N) (hG : IsClosed G.mats)
    (h : ℕ) [NeZero h] {β β' : ℝ} (hβ : β' ≤ 1) :
    ∃ d C : ℝ, 0 < d ∧ 0 ≤ C ∧ ∀ {c : ℝ}, 0 < c → c ≤ d →
      ∀ {m k : ℕ} [NeZero m] (D : Data (h := h) (m := m) (k := k) G β c), ∀ y ∈ D.S,
      ∀ u : Site (nn h m (k + 1) 0) → GLN, (∀ x, u x ∈ G.carrier) →
      (∀ b ∈ bondsIn (siteBox (up h m (k + 1) 0 y) (5 * (2 * h + 1))),
        ‖(D.U.gauge u b.1 b.2 : Mat) - 1‖ ≤
          (grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1) * c) →
      (∀ ν x, x ∈ siteBox (up h m (k + 1) 0 y) (9 * h + 4) →
        ‖AdF1 u D.A ν x - AdF1 u D.A ν (up h m (k + 1) 0 y)‖ ≤
          12 * ((9 * h + 4 : ℕ) : ℝ) *
            ((grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1)) ^ β' *
            (D.ρ / (grid h m (k + 1)).spacing (D.j + 1))) →
      ∀ ν, ∀ z ∈ ({y, y - unit _ ν} : Finset _),
        ‖(D.avgU.gauge (fun w ↦ u (up h m (k + 1) 0 w)) ν z : Mat) - 1‖ ≤
          C * ((grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1)) ∧
        ‖Ad (u (up h m (k + 1) 0 z))
            (firstMovedField D.U ((grid h m (k + 1)).spacing 0) D.A ν z) -
          AdF1 u D.A ν (up h m (k + 1) 0 y)‖ ≤
          C * ((grid h m k).spacing 0 / (grid h m (k + 1)).spacing (D.j + 1)) ^ β' *
            (D.ρ / (grid h m (k + 1)).spacing (D.j + 1)) := by
  obtain ⟨d₁, C₁, hd₁, hC₁, H₁⟩ := exists_norm_Ad_Qstep_sub_le G h
  obtain ⟨d₂, C₂, hd₂, hC₂, H₂⟩ := Data.exists_norm_firstRemainder_le G hG h (β := β)
  have hL := Lr_pos h
  refine ⟨min (min d₁ d₂) (min 1 (1 / (1024 * Lr h))),
    40 * Lr h + (C₁ + 12 * ((9 * h + 4 : ℕ) : ℝ) + C₂), by positivity, by positivity, ?_⟩
  intro c hc hcd m k _ D y hy u hu hb hosc ν z hz
  set a := (grid h m (k + 1)).spacing 0
  set a₀ := (grid h m k).spacing 0
  set t := (grid h m (k + 1)).spacing (D.j + 1)
  obtain ⟨⟨hc₁, hc₂⟩, hc₃, hc₄⟩ : (c ≤ d₁ ∧ c ≤ d₂) ∧ c ≤ 1 ∧ c ≤ 1 / (1024 * Lr h) := by
    simpa only [le_min_iff] using hcd
  have ht : 0 < t := (grid h m (k + 1)).spacing_pos (D.j + 1)
  have hq : 0 < a₀ / t := div_pos ((grid h m k).spacing_pos 0) ht
  obtain ⟨-, hq₁, hqβ⟩ := D.spacing_ratios hβ
  have hM := div_nonneg D.ρ_nonneg ht.le
  -- the two blocks of the bond
  obtain ⟨κ, hκ⟩ := exists_ne ν
  have hbox := boxes_subset_siteBox hκ.symm (dinf_liftSite_le hz)
  have h₀ := ((regB_subset_boxR _ _).trans Set.subset_union_left).trans hbox
  have h₁ := ((regB_cPlus_subset_boxR (up h m (k + 1) 0 z) ν).trans
    Set.subset_union_left).trans hbox
  have hn : 4 * h + 4 ≤ nn h m (k + 1) 0 :=
    four_mul_add_four_le_nn (NeZero.pos h) (NeZero.pos m) (Nat.succ_pos k)
  have hqc : 0 ≤ a₀ / t * c := by positivity
  have hqc' : a₀ / t * c ≤ c := mul_le_of_le_one_left hc.le hq₁
  refine ⟨?_, ?_⟩
  · have hsmall : 1024 * Lr h * (a₀ / t * c) ≤ 1 :=
      (le_div_iff₀' (by positivity)).1 (hqc'.trans hc₄)
    have key := norm_gauge_avgM_sub_one_le (by omega) hqc hsmall D.gauge hu hb h₀ h₁
    rw [cPlus_up (Nat.succ_pos k), ← Mcfg_LogM] at key
    refine LE.le.trans (b := 40 * (Lr h * (a₀ / t * c))) key ?_
    have : a₀ / t * c ≤ a₀ / t := mul_le_of_le_one_right hq.le hc₃
    calc _ ≤ 40 * (Lr h * (a₀ / t)) := by gcongr
      _ = 40 * Lr h * (a₀ / t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hq.le
  · -- the linear part
    have hlin := H₁ (Nat.succ_pos k) hn hqc (hqc'.trans hc₁) D.gauge hu hb
      (fun i x ↦ (Form1.norm_apply_le D.A i x).trans ((le_div_iff₀' ht).2 D.move)) h₀ h₁
      fun x hx ↦ hosc ν x (mem_siteBox.2 ((dinf_triangle x (up h m (k + 1) 0 z) _).trans (by
        have h₂ : dinf x (up h m (k + 1) 0 z) ≤ 3 * h + 1 := dinf_le_of_inBoxB_up hx
        have h₃ := dinf_liftSite_le hz
        omega)))
    -- the remainder
    have hrem := H₂ hc hc₂ D y hy u hu hb ν z hz
    have hsq : D.ρ ^ 2 / t ≤ D.ρ / t :=
      div_le_div_of_nonneg_right (by nlinarith [D.ρ_nonneg, D.ρ_le]) ht.le
    have e : firstMovedField (h := h) (m := m) (k := k) D.U a D.A ν z =
        Qstep h m (k + 1) 0 D.U D.A ν z +
          firstRemainder (h := h) (m := m) (k := k) D.U a D.A ν z :=
      congrFun₂ (firstMovedField_eq D.U a D.A
        (Complex.ofReal_ne_zero.2 ((grid h m (k + 1)).spacing_pos 0).ne')) ν z
    rw [e, Ad_add, add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add hlin
      ((G.opNorm_Ad (hu _) _).trans_le hrem)).trans ?_)
    have hlin' : C₁ * (a₀ / t * c) * (D.ρ / t) ≤ C₁ * (a₀ / t) ^ β' * (D.ρ / t) := by
      have := (mul_le_of_le_one_right hq.le hc₃).trans hqβ
      gcongr
    have hrem' : C₂ * (a₀ / t) * (D.ρ ^ 2 / t) ≤ C₂ * (a₀ / t) ^ β' * (D.ρ / t) := by gcongr
    have : 0 ≤ 40 * Lr h * (a₀ / t) ^ β' * (D.ρ / t) := by positivity
    linarith

end ChangeOfBase

end CoreLean.WilsonLoop
