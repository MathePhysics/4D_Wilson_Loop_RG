module

public import CoreLean.WilsonLoop.Core.AxialSmallnessOp
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.ListProd

/-!
# A bond between the two blocks of a coarse bond, in the operator norm, uniformly in `L`

Core `lem:block-bond-comparison` (`Continuum Limit Drafts/BALABAN_CORE.tex`), "A bond", for a bond
`b = (x, x + e_μ)` of `T^{(n)}` from the block `B¹(c₋)` to the block `B¹(c₊)` of a bond
`c = (μ, c₋)` of `T^{(n+1)}`: the closed path `γ_{c₋,x} · b · γ_{c₊,x+e_μ}⁻¹ · [c]⁻¹`, with the
axial paths `γ`, bounds `‖V(b) - V(γ_{c₋,x})⁻¹ V([c]) V(γ_{c₊,x+e_μ})‖` by the plaquettes of
`B¹(c)`, and `M(V)(c) = e^{iβ_c(V)} V([c])` with `β_c(V)` a mean of the logarithms of loops of
`B¹(c)`.  With the transports of the rule `𝔱` from the two centres in place of the axial paths,
this is `‖V(b) - V_𝔱(c₋, x)⁻¹ M(V)(c) V_𝔱(c₊, x + e_μ)‖ ≤ 26 L² β` for plaquettes at most `β` in
the operator norm, once `L² β` is below a number which depends on `G` and `r_G` only.

The same bound for two fields with the same transports gives the case "Bonds between the blocks"
of `lem:axial-smallness` in the operator norm, uniformly in `L`, and with the case of one block
(`Core/AxialSmallnessOp.lean`) the whole lemma.

## Main statements

* `CoreLean.WilsonLoop.norm_mul_mul_sub_mul_mul_le`: products of three unitary matrices differ
  by at most the sum of the differences of their factors.
* `CoreLean.WilsonLoop.norm_val_sub_hol_stair_le`: on the lattice, the bond from the first block
  of a coarse bond to the second against the axial paths and the straight path between the
  centres (`eq:axial-strip` and the operator `R_z` of the proof of `lem:axial-smallness`).
* `CoreLean.WilsonLoop.norm_avgM_sub_hol_segZ_le`: on the lattice, the average of a bond against
  its straight path, `‖M(V)(c) - V([c])‖ ≤ (π/2)(4Lh + 6h²) β` (`def:average`, the bound of
  `lem:average-domain`(i) on the exponent `β_c(V)`).
* `CoreLean.WilsonLoop.exists_norm_blockTransport_sub_hol_stair_le`: on the lattice, the transport
  of a rule against the axial path, `2π · 6h² β` (`eq:axial-path-transport`), uniformly in `h`.
* `CoreLean.WilsonLoop.exists_norm_val_sub_transport_mul_stepAverage_le`: **a bond between the two
  blocks**, against the transports of the rule and the average, uniformly in `L`.
* `CoreLean.WilsonLoop.exists_norm_mul_inv_sub_one_le_of_transport_eq_of_stepAverage_of_norm_le`:
  **`lem:axial-smallness`** in the operator norm, uniformly in `L`, for all the bonds of the two
  blocks: `‖V(b) V₀(b)⁻¹ - 1‖ ≤ 59 L² β + α₁`.

## Implementation notes

* **The Core's route.**  The bond between the blocks is compared with the transports and the
  average directly, as in the proof of `lem:block-bond-comparison`: the closed path of the axial
  paths (upstream's `LatticePaths.strip` and `LatticePaths.front_segment`), the transports against
  the axial paths (upstream's `LatticeKappa.transport_lattice`, whose radius is uniform), and the
  average against the straight path, bounded here through the radius `r_G` of the logarithm
  (`GaugeGroup.IsLogRadius`).  Upstream's own estimates of the average
  (`MeanTransports.GaugeGroup'.avg_path_factor`, `LatticeKappa.axial_between_lattice`) choose
  their radius after the index types of the average, so after `L`, and are not used.

## References

* Core, `lem:block-bond-comparison` ("A bond"), `lem:axial-smallness`, `def:average`,
  `lem:average-domain`(i), `def:transports`, `lem:logarithm`(ii), (iii).
-/

@[expose] public section

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths LatticeKappa BlockPaths BlockHolonomies RelativeAverage AxialReference
  AxialStraightLattice AverageHolo

namespace WilsonLoop

/-! ### Products of unitary matrices -/

/-- The products of three unitary matrices differ by at most the sum of the differences of their
factors (`List.norm_prod_map_sub_prod_map_le`). -/
theorem norm_mul_mul_sub_mul_mul_le [NeZero N] {a b c a' b' c' : GLN} (ha : IsU a) (hb : IsU b)
    (hc : IsU c) (ha' : IsU a') (hb' : IsU b') (hc' : IsU c') :
    ‖((a * b * c : GLN) : Mat) - (a' * b' * c' : GLN)‖ ≤
      ‖(a : Mat) - a'‖ + ‖(b : Mat) - b'‖ + ‖(c : Mat) - c'‖ := by
  have h1 {g : GLN} (hg : IsU g) : ‖(g : Mat)‖ ≤ 1 := (CStarRing.norm_of_mem_unitary hg).le
  simpa [mul_assoc, add_assoc] using List.norm_prod_map_sub_prod_map_le [(a, a'), (b, b'), (c, c')]
    (f := fun p ↦ (p.1 : Mat)) (g := fun p ↦ (p.2 : Mat)) (by simp [h1 ha, h1 hb, h1 hc])
    (by simp [h1 ha', h1 hb', h1 hc'])

/-! ### The bond between the blocks on the lattice -/

/-- **A bond from the first block of a coarse bond to the second** (Core, the proof of
`lem:block-bond-comparison`, "A bond"; `eq:axial-strip` and the operator `R_z` of the proof of
`lem:axial-smallness`): let `U` be a gauge configuration whose plaquettes with corners in the two
blocks of half-width `h` about `y` and about `y + L e_μ`, `L = 2h + 1`, are at most `β ≥ 0` in the
operator norm.  The bond from `w = y + m`, `m ∈ [-h, h]⁴` with `m_μ = h`, in the direction `μ`
leaves the first block for the second, and
`‖U(w, w + e_μ) - U(τ_w)⁻¹ U([c]) U(τ'_{w + e_μ})‖ ≤ 3h (2h + 2) β`, with the staircase paths `τ_w`
from `y` and `τ'_{w + e_μ}` from `y + L e_μ` in the increasing order of the coordinates and the
straight path `[c]` of `L` bonds from `y`. -/
theorem norm_val_sub_hol_stair_le {n : ℕ} [NeZero n] {U : Config N n} (hU : U.IsGaugeField)
    {y : Site n} {h : ℕ} {μ : Fin 4} {β : ℝ} (hβ : 0 ≤ β)
    (hP : PlaqBound U (boxR y (loB h) (hiB h μ)) β) {m : Fin 4 → ℤ} (hm : InM h m)
    (hmμ : m μ = h) :
    ‖(U.val ⟨ofs y m, μ, true⟩ : Mat) -
        ((U.hol (stair y m [0, 1, 2, 3] 0))⁻¹ * U.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ)) *
          U.hol (stair (ofs y (Pi.single μ ((2 * h + 1 : ℕ) : ℤ)))
            (m + Pi.single μ 1 - Pi.single μ ((2 * h + 1 : ℕ) : ℤ)) [0, 1, 2, 3] 0) : GLN)‖ ≤
      3 * h * (2 * h + 2) * β := by
  obtain ⟨Pre, Post, hSplit⟩ := exists_split μ
  have hnd : (Pre ++ μ :: Post).Nodup := by rw [hSplit]; decide
  set L : ℤ := ((2 * h + 1 : ℕ) : ℤ) with hL
  set n' : Fin 4 → ℤ := m + Pi.single μ 1 - Pi.single μ L with hn'
  have hn'M : InM h n' := fun σ ↦ by
    rcases eq_or_ne σ μ with rfl | hσ
    · simp only [hn', hL, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, hmμ]
      push_cast
      omega
    · simpa only [hn', Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero, sub_zero]
        using hm σ
  have hm1 : InP h μ (m + Pi.single μ 1) := fun σ ↦ by
    refine ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
    · simpa only [Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero] using hm σ
    · subst hσ
      simp only [Pi.add_apply, Pi.single_eq_same, hmμ]
      omega
  have h0 : LatticePaths.InBox (loB h) (hiB h μ) 0 := inBox_M (inM_zero h)
  have s := strip hU hβ hP m Pre Post μ hnd h0 (inBox_M hm) (inBox_P hm1)
  have f := front_segment hU hβ hP n' Pre Post μ hnd L h0 (inBox_P (inP_update hn'M))
  rw [offs_perm m (by rw [hSplit]), hSplit] at s
  rw [show n' + Pi.single μ L = m + Pi.single μ 1 from sub_add_cancel _ _, hSplit, hL,
    Int.natAbs_natCast] at f
  have hs₁ := sum_le_three hm (split_length hSplit).2
  have hs₂ := sum_le_three hn'M (split_length hSplit).1
  set A := U.hol (stair y m [0, 1, 2, 3] 0)
  set A' := U.hol (stair y (m + Pi.single μ 1) [0, 1, 2, 3] 0)
  set K := U.hol (segZ μ y L)
  set Γ := U.hol (stair (ofs y (Pi.single μ L)) n' [0, 1, 2, 3] 0)
  set v := U.val ⟨ofs y m, μ, true⟩
  have uA : IsU A := hol_isU hU _
  have uA' : IsU A' := hol_isU hU _
  have uK : IsU K := hol_isU hU _
  have uΓ : IsU Γ := hol_isU hU _
  have uv : IsU v := val_isU hU _
  rw [← norm_mul_inv_sub_one'' ((uA.inv.mul uK).mul uΓ),
    norm_sub_one_eq_of_eq (Y := A⁻¹ * ((A * v * A'⁻¹) * (A' * (K * Γ)⁻¹)) * A⁻¹⁻¹) (by group),
    norm_conj_sub_one' uA.inv]
  refine (norm_mul_sub_one_le ((uA.mul uv).mul uA'.inv)).trans ?_
  have e₁ := mul_le_mul_of_nonneg_right hs₁ hβ
  have e₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs₂ (Nat.cast_nonneg (2 * h + 1))) hβ
  push_cast at e₁ e₂ f s ⊢
  linarith

/-! ### The average against the straight path on the lattice -/

/-- **The average of a bond against its straight path** (Core, `def:average`, and the bound of
`lem:average-domain`(i) on the exponent `β_c(U)` by `lem:logarithm`(iii), in the operator norm):
let `U` be a configuration with values in `G` whose plaquettes with corners in the two blocks of
half-width `h` about `y` and `y + L e_μ`, `L = 2h + 1`, are at most `β ≥ 0`, with
`ε = (4Lh + 6h²) β ≤ r_G`.  The loops of the bond lie within `ε` of `1`
(`LatticePaths.loop_bound`), the exponents of their logarithms have norms at most `(π/2) ε`
(`lem:logarithm`(iii)) and lie in `𝔤`, hence so does their mean `β_c(U)`, and
`‖M(U)(c) - U([c])‖ = ‖e^{iβ_c(U)} - 1‖ ≤ ‖β_c(U)‖ ≤ (π/2) ε`. -/
theorem norm_avgM_sub_hol_segZ_le {G : GaugeGroup N} (hG : G.LieInput) {r : ℝ}
    (hr : G.IsLogRadius r) {n : ℕ} [NeZero n] {U : Config N n} (hU : IsGField G U) {y : Site n}
    {h : ℕ} {μ : Fin 4} {β : ℝ} (hβ : 0 ≤ β) (hP : PlaqBound U (boxR y (loB h) (hiB h μ)) β)
    (hsmall : (4 * ((2 * h + 1 : ℕ) : ℝ) * h + 6 * (h : ℝ) ^ 2) * β ≤ r) :
    ‖(avgM U y μ h : Mat) - U.hol (segZ μ y ((2 * h + 1 : ℕ) : ℤ))‖ ≤
      Real.pi / 2 * ((4 * ((2 * h + 1 : ℕ) : ℝ) * h + 6 * (h : ℝ) ^ 2) * β) := by
  set ε := (4 * ((2 * h + 1 : ℕ) : ℝ) * h + 6 * (h : ℝ) ^ 2) * β with hε
  have hε0 : 0 ≤ ε := by positivity
  have hloop (x : Pts h) (Γ Γ' : Ords (offP h x)) :
      ‖((U.hol (lpath y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat) - 1‖ ≤ ε := by
    rw [← loop_eq_hol]
    exact loop_bound hU.gauge hβ hP μ (2 * h + 1) (offP h x) (natAbs_le (offP_inM h x))
      (inBox_M (inM_zero h)) (inBox_M (offP_inM h x))
      (by simpa only [add_zero] using inBox_P (inP_shift (μ := μ) (inM_zero h)))
      (inBox_P (inP_shift (offP_inM h x))) _ _ (ordG_perm h x Γ) (ordG_perm h x Γ')
  have hlog (x : Pts h) (Γ Γ' : Ords (offP h x)) :
      ‖(1 / Complex.I : ℂ) •
          LogM ((U.hol (lpath y μ (2 * h + 1) (offP h) (ordG h) x Γ Γ') : GLN) : Mat)‖ ≤
        Real.pi / 2 * ε :=
    (hr.norm_smul_logM_le (hU.hol_mem _) ((hloop x Γ Γ').trans hsmall)).trans
      (mul_le_mul_of_nonneg_left (hloop x Γ Γ') (by positivity))
  have hβn : ‖betaLog U y μ (2 * h + 1) (offP h) (ordG h)‖ ≤ Real.pi / 2 * ε :=
    Average.norm_wsum_le _ (by positivity) hlog
  have hβG : betaLog U y μ (2 * h + 1) (offP h) (ordG h) ∈ G.lie :=
    hG.sum_mem _ fun x _ ↦ hG.sum_mem _ fun Γ _ ↦ hG.sum_mem _ fun Γ' _ ↦ by
      rw [GaugeGroup.wt_eq]
      exact G.smul_mem_lie (hr.smul_logM_mem_lie (hU.hol_mem _) ((hloop x Γ Γ').trans hsmall)) _
  have hπ : ‖betaLog U y μ (2 * h + 1) (offP h) (ordG h)‖ ≤ Real.pi := by
    have := hr.lt_one
    nlinarith [Real.pi_pos]
  rw [avgM, avgLogU, ← norm_mul_inv_sub_one'' (hol_isU hU.gauge _), mul_inv_cancel_right,
    expU_val]
  exact (ChartBounds.chart_iii hβG.1 hπ).1.trans hβn

/-! ### The transport against the axial path on the lattice -/

/-- The smallness `(2h + 1)² β ≤ min (r/2) (1/1536)` gives the two conditions `6h² β ≤ r` and
`512 (π/2) 6h² β ≤ 1` of upstream's lattice estimates of the transports
(`LatticeKappa.transport_lattice`, `LatticeKappa.axial_one_block_lattice`), since
`4h² ≤ (2h+1)²`. -/
private theorem six_mul_sq_mul_le_of_sq_mul_le {h : ℕ} {β r : ℝ} (hβ : 0 ≤ β) (hr : 0 ≤ r)
    (H : ((2 * h + 1 : ℕ) : ℝ) ^ 2 * β ≤ min (r / 2) (1 / 1536)) :
    6 * (h : ℝ) ^ 2 * β ≤ r ∧ 512 * (Real.pi / 2 * (6 * (h : ℝ) ^ 2 * β)) ≤ 1 := by
  have h6 : 6 * (h : ℝ) ^ 2 * β ≤ 3 / 2 * (((2 * h + 1 : ℕ) : ℝ) ^ 2 * β) := by
    have : 4 * (h : ℝ) ^ 2 ≤ ((2 * h + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ h)]
    nlinarith
  have h1 := H.trans (min_le_left _ _)
  have h2 := H.trans (min_le_right _ _)
  have hπ := mul_le_mul_of_nonneg_right Real.pi_le_four
    (show 0 ≤ 6 * (h : ℝ) ^ 2 * β by positivity)
  exact ⟨by linarith, by nlinarith⟩

/-- **The transport of a rule against the axial path, uniformly in the block** (Core,
`eq:axial-path-transport`, in the operator norm): there is a number `c > 0`, depending on `G` only,
such that for each rule `t`, every configuration `V` with values in `G` and every `h ≥ 1`, if the
plaquettes of `V` in the block of half-width `h` about `z` are at most `β ≥ 0` with
`(2h + 1)² β ≤ c`, the transport `V_t(z, x)` of the rule lies within `2π · 6h² β` of the value of
`V` on the axial path from `z` to `x`.  It is upstream's `LatticeKappa.transport_lattice` for the
rule `.mean`, and the value on the path for `.axial`. -/
theorem exists_norm_blockTransport_sub_hol_stair_le [NeZero N] (G : GaugeGroup N)
    (hG : IsClosed G.mats) :
    ∃ c : ℝ, 0 < c ∧ ∀ (t : RetainedGauge.TransportRule) {n : ℕ} [NeZero n] (V : Config N n),
      IsGField G V → ∀ (z : Site n) (h : ℕ) (β : ℝ), 1 ≤ h → 0 ≤ β →
      ((2 * h + 1 : ℕ) : ℝ) ^ 2 * β ≤ c → PlaqBound V (RetainedCloseTransports.block z h) β →
      ∀ x : Pts h, ‖(RetainedGauge.blockTransport t V z h x : Mat) -
        V.hol (stair z (offP h x) [0, 1, 2, 3] 0)‖ ≤ 2 * Real.pi * (6 * (h : ℝ) ^ 2 * β) := by
  obtain ⟨r, hr, H⟩ := transport_lattice G hG
  obtain ⟨c₀, hc₀, hdef⟩ := RetainedCloseTransports.exists_meanDefined_of_plaqBound G hG
  refine ⟨min (min (r / 2) (1 / 1536)) c₀, by positivity,
    fun t n _ V hV z h β hh hβ hβc hP x ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := six_mul_sq_mul_le_of_sq_mul_le hβ hr.le (hβc.trans (min_le_left _ _))
  exact H V hV z (loB h) (fun _ ↦ (h : ℤ)) β hβ hP (offP h x) (inM_zero h) (offP_inM h x) h
    (natAbs_le (offP_inM h x)) h₁ h₂ (by rw [P4_length]; norm_num) t.orders t.orders_perm i0
    t.orders_i0 _ (t.isMeanOf_blockTransport V z h x
      (hdef V z h (fun b _ _ ↦ hV.val_mem b) β hh hβ (hβc.trans (min_le_right _ _)) hP x))

/-! ### A bond between the two blocks of a coarse bond -/

/-- For unitary `a`, `b`, `‖a⁻¹ - b⁻¹‖ = ‖a - b‖`. -/
theorem norm_inv_sub_inv_of_isU {a b : GLN} (ha : IsU a) (hb : IsU b) :
    ‖((a⁻¹ : GLN) : Mat) - (b⁻¹ : GLN)‖ = ‖(a : Mat) - b‖ := by
  rw [inv_val_eq_star ha, inv_val_eq_star hb, ← star_sub, norm_star]

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **A bond between the two blocks of a coarse bond, against the transports and the average**
(Core, the proof of `lem:block-bond-comparison`, "A bond", with the transports of the rule in place
of the axial paths): there is a number `c > 0`, depending on `G` and `r_G` only, with the following
property.  Let `𝔱` be one of the rules `ax`, `m` (`TransportRule.ofRetained`), `c = (μ, y)` a bond
of `T^{(n+1)}`, and `V` a gauge field of `T^{(n)}` whose plaquettes `p_{μν}(x)`, `μ < ν`, with
corners in the two blocks `B¹(c)` are at most `β ≥ 0` in the operator norm, `L² β ≤ c`.  Then every
bond `b = (x, x + e_μ)` from `B¹(y)` to `B¹(y + e_μ)` has
`‖V(b) - V_𝔱(y, x)⁻¹ M(V)(c) V_𝔱(y + e_μ, x + e_μ)‖ ≤ 26 L² β`.

The closed path `γ_{y,x} · b · γ_{y+e_μ,x+e_μ}⁻¹ · [c]⁻¹` of the axial paths bounds `V(b)` against
`V(γ_{y,x})⁻¹ V([c]) V(γ_{y+e_μ,x+e_μ})` (`norm_val_sub_hol_stair_le`), the transports lie within
`2π · 6h² β` of the axial paths (`exists_norm_blockTransport_sub_hol_stair_le`), and the average
within `(π/2)(4Lh + 6h²) β` of `V([c])` (`norm_avgM_sub_hol_segZ_le`), `h = (L - 1)/2`. -/
theorem exists_norm_val_sub_transport_mul_stepAverage_le (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Scales) (t : RetainedGauge.TransportRule) (n : ℕ)
      (hn : n + 1 ≤ S.k) (V : GField G (S.cellNum n)) (β : ℝ), 0 ≤ β →
      (S.L : ℝ) ^ 2 * β ≤ c → ∀ (μ : Fin 4) (y : Site (S.cellNum (n + 1))),
      (∀ p ∈ plaquettesIn (S.bondPts hn (μ, y)),
        ‖((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ β) →
      ∀ x : Site (S.cellNum n),
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) x = y →
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) (x + unit _ μ) =
          y + unit _ μ →
        ‖(((V μ x : G.carrier) : GLN) : Mat) -
          ((((TransportRule.ofRetained S hr hG t).transport n hn V x)⁻¹ *
            stepAverage S hr n hn V μ y *
            (TransportRule.ofRetained S hr hG t).transport n hn V (x + unit _ μ) : G.carrier) :
              GLN)‖ ≤ 26 * S.L ^ 2 * β := by
  obtain ⟨c₃, hc₃, H₃⟩ := exists_norm_blockTransport_sub_hol_stair_le G G.isClosed_mats
  have hsN1 : 1 ≤ Real.sqrt (N : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hϱ : 0 < GaugeGroup.meanRadiusOf r := GaugeGroup.meanRadiusOf_pos hr.pos
  have hr0 := hr.pos
  refine ⟨min (min c₃ (r / (4 * Real.sqrt N))) (GaugeGroup.meanRadiusOf r / (2 * Real.sqrt N)),
    lt_min (lt_min hc₃ (by positivity)) (by positivity), ?_⟩
  intro S t n hn V β hβ hβc μ y hP x hx hx'
  set h := (S.L - 1) / 2 with hh
  have hL : ((2 * h + 1 : ℕ) : ℝ) = S.L :=
    congrArg Nat.cast S.L_eq_two_mul_blockRadius_add_one.symm
  have hLZ : ((2 * h + 1 : ℕ) : ℤ) = S.L :=
    congrArg Nat.cast S.L_eq_two_mul_blockRadius_add_one.symm
  have h1 : 1 ≤ h := by have := S.three_le_L; omega
  -- the smallness conditions
  have hβ₃ : ((2 * h + 1 : ℕ) : ℝ) ^ 2 * β ≤ c₃ := by
    rw [hL]; exact hβc.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hβr : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * β) ≤ r := by
    have h2 : (S.L : ℝ) ^ 2 * β * (4 * Real.sqrt N) ≤ r :=
      (le_div_iff₀ (by positivity)).1 (hβc.trans ((min_le_left _ _).trans (min_le_right _ _)))
    linarith
  have h6 : 6 * (h : ℝ) ^ 2 ≤ 3 / 2 * (S.L : ℝ) ^ 2 := by
    rw [← hL]
    push_cast
    nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
  have hρ : Real.sqrt N * (6 * (h : ℝ) ^ 2 * β) ≤ GaugeGroup.meanRadiusOf r := by
    have h2 : (S.L : ℝ) ^ 2 * β * (2 * Real.sqrt N) ≤ GaugeGroup.meanRadiusOf r :=
      (le_div_iff₀ (by positivity)).1 (hβc.trans (min_le_right _ _))
    nlinarith [mul_le_mul_of_nonneg_right h6 hβ]
  have hsmall : (4 * ((2 * h + 1 : ℕ) : ℝ) * h + 6 * (h : ℝ) ^ 2) * β ≤ r := by
    have : 4 * ((2 * h + 1 : ℕ) : ℝ) * h + 6 * (h : ℝ) ^ 2 ≤ 4 * (S.L : ℝ) ^ 2 := by
      rw [← hL]
      push_cast
      nlinarith [(Nat.cast_nonneg h : (0 : ℝ) ≤ _)]
    nlinarith [mul_le_mul_of_nonneg_right this hβ]
  -- the centres of the two blocks and the offsets of the two ends of the bond
  set y₀ := S.centreChild n hn y with hy₀
  have hcm : S.blockCentre n hn x = y₀ := congrArg (S.centreChild n hn) hx
  have hcp : S.blockCentre n hn (x + unit _ μ) = ofs y₀ (Pi.single μ (S.L : ℤ)) :=
    (congrArg (S.centreChild n hn) hx').trans (S.centreChild_add_unit hn y μ)
  set m := S.axialOffset hn x with hm_def
  have hm : InM h m := S.inM_axialOffset hn x
  have hx₀ : ofs y₀ m = x := hcm ▸ S.ofs_axialOffset hn x
  have hxe : ofs y₀ (m + Pi.single μ 1) = x + unit _ μ := by
    rw [ofs_add_single, one_smul, hx₀]
  have hmμ : m μ = h := by
    by_contra hne
    have hb : ∀ σ, ((m + Pi.single μ 1 : Fin 4 → ℤ) σ).natAbs ≤ (S.L - 1) / 2 := fun σ ↦ by
      have := hm σ
      rcases eq_or_ne σ μ with rfl | hσ
      · simp only [Pi.add_apply, Pi.single_eq_same]
        omega
      · simp only [Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero]
        omega
    have e := S.parent_ofs_blockCentre hn (z := x) hb
    rw [hcm] at e
    exact add_unit_ne (by have := S.two_le_cellNum (n + 1); omega) y μ
      (hx'.symm.trans ((congrArg (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn))
        hxe).symm.trans (e.trans hx)))
  set m' := m + Pi.single μ 1 - Pi.single μ ((2 * h + 1 : ℕ) : ℤ) with hm'_def
  have hm' : ∀ σ, (m' σ).natAbs ≤ (S.L - 1) / 2 := fun σ ↦ by
    have := hm σ
    rcases eq_or_ne σ μ with rfl | hσ
    · simp only [hm'_def, Pi.sub_apply, Pi.add_apply, Pi.single_eq_same, hmμ]
      push_cast
      omega
    · simp only [hm'_def, Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hσ, add_zero, sub_zero]
      omega
  have hxe' : ofs (ofs y₀ (Pi.single μ (S.L : ℤ))) m' = x + unit _ μ := by
    rw [ofs_ofs, ← hxe, hm'_def, hLZ]
    congr 1
    abel
  have hoff : S.axialOffset hn (x + unit _ μ) = m' := by
    have e := S.axialOffset_ofs_blockCentre hn (z := x + unit _ μ) hm'
    rwa [hcp, hxe'] at e
  -- the plaquettes of the blocks
  have hB : ∀ z : Site (S.cellNum n),
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z = y ∨
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z = y + unit _ μ →
      PlaqBound V.toConfig (RegB (S.blockCentre n hn z) h) β := fun z hz ↦
    S.plaqBound_regB_blockCentre_of_norm_le hn fun p hp ↦
      hP p (plaquettesIn_mono (S.blockPts_subset_bondPts (c := (μ, y)) hz) hp)
  have hPtwo : PlaqBound V.toConfig (boxR y₀ (loB h) (hiB h μ)) β :=
    plaqBound_mono (fun z hz ↦ Finset.mem_coe.2 ((S.mem_twoBlocks_centreChild_iff hn).1 hz))
      (plaqBound_toConfig_iff.2 hP)
  -- the transports against the axial paths
  have hT : ∀ z : Site (S.cellNum n),
      CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z = y ∨
        CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z = y + unit _ μ →
      ‖((((TransportRule.ofRetained S hr hG t).transport n hn V z : G.carrier) : GLN) : Mat) -
        V.toConfig.hol (stair (S.blockCentre n hn z) (S.axialOffset hn z) [0, 1, 2, 3] 0)‖ ≤
        2 * Real.pi * (6 * (h : ℝ) ^ 2 * β) := fun z hz ↦ by
    have e := TransportRule.ofRetained_transport_ofs_blockCentre hr hG t hn hβ
      ((hB z hz).plaqBoundHS hβ) hρ (S.blockPt hn z)
    rw [S.ofs_offP_blockPt] at e
    have := H₃ t V.toConfig V.isGField_toConfig (S.blockCentre n hn z) h β h1 hβ hβ₃ (hB z hz)
      (S.blockPt hn z)
    rwa [← e, S.offP_blockPt] at this
  have hTm := hT x (Or.inl hx)
  have hTp := hT (x + unit _ μ) (Or.inr hx')
  rw [hcm] at hTm
  rw [hcp, hoff] at hTp
  -- the average against the straight path
  have hM : ((stepAverage S hr n hn V μ y : G.carrier) : GLN) = avgM V.toConfig y₀ μ h :=
    S.coe_stepAverage_eq_avgM_centreChild hn hr hβ hβr μ y fun z ν ν' hz ↦
      plaqDev_le_of_forall_mem_plaquettesIn hβ
        (fun p hp ↦ (hs_le_opNorm (NeZero.pos N) _).trans (hP p hp)) hz
  have hA := norm_avgM_sub_hol_segZ_le hG hr V.isGField_toConfig hβ hPtwo hsmall
  -- the closed path of the axial paths
  have hS := norm_val_sub_hol_stair_le V.isGField_toConfig.gauge hβ hPtwo hm hmμ
  rw [hx₀, ← hm'_def] at hS
  rw [← hm_def] at hTm
  rw [← hLZ] at hTp
  rw [← hM] at hA
  -- the three factors
  have hU := V.isGField_toConfig.gauge
  have e := norm_mul_mul_sub_mul_mul_le (hol_isU hU (stair y₀ m [0, 1, 2, 3] 0)).inv
    (hol_isU hU (segZ μ y₀ ((2 * h + 1 : ℕ) : ℤ))) (hol_isU hU _)
    (isU_of_mem ((TransportRule.ofRetained S hr hG t).transport n hn V x).2).inv
    (isU_of_mem (stepAverage S hr n hn V μ y).2)
    (isU_of_mem ((TransportRule.ofRetained S hr hG t).transport n hn V (x + unit _ μ)).2)
    (c := V.toConfig.hol (stair (ofs y₀ (Pi.single μ ((2 * h + 1 : ℕ) : ℤ))) m' [0, 1, 2, 3] 0))
  rw [norm_inv_sub_inv_of_isU (hol_isU hU _) (isU_of_mem (Subtype.prop _))] at e
  rw [norm_sub_rev] at hTm hTp hA
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hS e).trans ?_)
  -- the arithmetic
  have hπ := Real.pi_lt_d2
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have key : (6 + 31 * Real.pi) * (h : ℝ) ^ 2 + (6 + 2 * Real.pi) * h ≤
      26 * ((2 * h + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hπ.le (sq_nonneg (h : ℝ)),
      mul_le_mul_of_nonneg_right hπ.le hh0]
  rw [← hL]
  push_cast at hTm hTp hA key ⊢
  nlinarith [mul_le_mul_of_nonneg_right key hβ]

/-- **`lem:axial-smallness`, operator norm, uniformly in `L`** (Core, the lemma for the rules `ax`
and `m`, both cases of its proof): there is a number `c > 0`, depending on `G` and `r_G` only, with
the following property.  Let `c = (ρ, y₁)` be a bond of `T^{(i+1)}`, `i + 1 ≤ k`, and `V₀`, `V`
gauge fields of `T^{(i)}` such that

* (i) the plaquettes of `V₀` and of `V` with corners in `B¹(c)` are at most `β ≥ 0` in the operator
  norm, `L² β ≤ c`;
* (ii) the transports `V_𝔱(y, x) = V₀_𝔱(y, x)` agree at the points `x` of `B¹(c)`;
* (iii) `‖M(V)(c) M(V₀)(c)⁻¹ - 1‖ ≤ α₁`.

Then `‖V(b) V₀(b)⁻¹ - 1‖ ≤ 59 L² β + α₁` for every bond `b` of `T^{(i)}` with both ends in
`B¹(c)`.  With `β = α₀ L⁻²` this is the Core's `C_ax α₀ + α₁` without the factor `√N` of its
Hilbert–Schmidt hypothesis, and with no smallness condition on `α₁`.

A bond in one block is `exists_norm_mul_inv_sub_one_le_of_transport_eq_of_norm_le`.  A bond `b`
between the blocks is within `26 L² β` of `V_𝔱(c₋, x)⁻¹ M(V)(c) V_𝔱(c₊, x + e_ρ)` and `V₀(b)` of
the same with `M(V₀)(c)`, by `exists_norm_val_sub_transport_mul_stepAverage_le`; the two differ by
`‖M(V)(c) - M(V₀)(c)‖ ≤ α₁`. -/
theorem exists_norm_mul_inv_sub_one_le_of_transport_eq_of_stepAverage_of_norm_le
    (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : Scales) (t : RetainedGauge.TransportRule) (i : ℕ)
      (hi : i + 1 ≤ S.k) (V₀ V : GField G (S.cellNum i)) (β : ℝ), 0 ≤ β →
      (S.L : ℝ) ^ 2 * β ≤ c → ∀ (ρ : Fin 4) (y₁ : Site (S.cellNum (i + 1))),
      (∀ p ∈ plaquettesIn (S.bondPts hi (ρ, y₁)),
        ‖((plaq V₀.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ β) →
      (∀ p ∈ plaquettesIn (S.bondPts hi (ρ, y₁)),
        ‖((plaq V.toConfig p.2.1 p.2.2 p.1 : GLN) : Mat) - 1‖ ≤ β) →
      (∀ z ∈ S.bondPts hi (ρ, y₁),
        (TransportRule.ofRetained S hr hG t).transport i hi V z =
          (TransportRule.ofRetained S hr hG t).transport i hi V₀ z) →
      ∀ {α₁ : ℝ},
      ‖(((stepAverage S hr i hi V ρ y₁ * (stepAverage S hr i hi V₀ ρ y₁)⁻¹ : G.carrier) : GLN) :
          Mat) - 1‖ ≤ α₁ →
      ∀ (σ : Fin 4), ∀ z ∈ S.bondPts hi (ρ, y₁), z + unit _ σ ∈ S.bondPts hi (ρ, y₁) →
        ‖(((V σ z * (V₀ σ z)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤ 59 * S.L ^ 2 * β + α₁ := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_norm_mul_inv_sub_one_le_of_transport_eq_of_norm_le hr hG
  obtain ⟨c₂, hc₂, H₂⟩ := exists_norm_val_sub_transport_mul_stepAverage_le hr hG
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂,
    fun S t i hi V₀ V β hβ hβc ρ y₁ hP₀ hP htr α₁ hM σ z hz hz' ↦ ?_⟩
  have hα₁ : 0 ≤ α₁ := (norm_nonneg _).trans hM
  have hLβ : 0 ≤ (S.L : ℝ) ^ 2 * β := by positivity
  rcases S.parent_add_unit_eq_or_of_mem_bondPts hi hz hz' with h | ⟨rfl, h₁, h₂⟩
  · -- a bond in one block
    have hsub := S.blockPts_subset_bondPts (hn := hi) (c := (ρ, y₁)) (Scales.mem_bondPts.1 hz)
    have := H₁ S t i hi V₀ V β hβ (hβc.trans (min_le_left _ _)) _
      (fun p hp ↦ hP₀ p (plaquettesIn_mono hsub hp)) (fun p hp ↦ hP p (plaquettesIn_mono hsub hp))
      (fun w hw ↦ htr w (hsub (Scales.mem_blockPts.2 hw))) σ z rfl h
    linarith
  · -- a bond between the blocks
    have e := H₂ S t i hi V β hβ (hβc.trans (min_le_right _ _)) σ y₁ hP z h₁ h₂
    have e₀ := H₂ S t i hi V₀ β hβ (hβc.trans (min_le_right _ _)) σ y₁ hP₀ z h₁ h₂
    rw [htr z hz, htr _ hz'] at e
    set T := (TransportRule.ofRetained S hr hG t).transport i hi V₀ z
    set T' := (TransportRule.ofRetained S hr hG t).transport i hi V₀ (z + unit _ σ)
    have hX := norm_mul_mul_sub_mul_mul_le (isU_of_mem T⁻¹.2)
      (isU_of_mem (stepAverage S hr i hi V σ y₁).2) (isU_of_mem T'.2) (isU_of_mem T⁻¹.2)
      (isU_of_mem (stepAverage S hr i hi V₀ σ y₁).2) (isU_of_mem T'.2)
    simp only [sub_self, norm_zero, zero_add, add_zero] at hX
    rw [Subgroup.coe_mul, Subgroup.coe_inv, norm_mul_inv_sub_one'' (isU_of_mem (Subtype.prop _))]
      at hM ⊢
    rw [norm_sub_rev] at e₀
    have t₁ := norm_sub_le_norm_sub_add_norm_sub (((V σ z : G.carrier) : GLN) : Mat)
      (((T⁻¹ * stepAverage S hr i hi V σ y₁ * T' : G.carrier) : GLN) : Mat)
      (((V₀ σ z : G.carrier) : GLN) : Mat)
    have t₂ := norm_sub_le_norm_sub_add_norm_sub
      (((T⁻¹ * stepAverage S hr i hi V σ y₁ * T' : G.carrier) : GLN) : Mat)
      (((T⁻¹ * stepAverage S hr i hi V₀ σ y₁ * T' : G.carrier) : GLN) : Mat)
      (((V₀ σ z : G.carrier) : GLN) : Mat)
    have := hX.trans hM
    push_cast at t₁ t₂ e e₀ this ⊢
    linarith

/-- **`lem:axial-smallness`** (Core, for the rules `ax` and `m`, with the Core's Hilbert–Schmidt
hypotheses): there is a number `c_ax > 0`, depending on `G` and `r_G` only, such that for each of
the two rules `𝔱` (`TransportRule.ofRetained`), all gauge fields `V₀`, `V` of `T^{(i)}`,
`i + 1 ≤ k`, every `0 ≤ α₀ ≤ c_ax` and every bond `c̃ = (ρ, ỹ)` of `T^{(i+1)}`: if

* (i) the plaquettes of `V₀` and of `V` with corners in `B¹(ỹ) ∪ B¹(ỹ + e_ρ)` are at most
  `α₀ L⁻²`,
* (ii) the transports `V_𝔱 = V₀_𝔱` from `ỹ` and from `ỹ + e_ρ` to the points of their blocks agree,
* (iii) `‖M(V)(c̃) M(V₀)(c̃)⁻¹ - 1‖ ≤ α₁`,

then `‖V(b) V₀(b)⁻¹ - 1‖ ≤ 59 √N α₀ + α₁` for every bond `b` of `T^{(i)}` with both ends in the
two blocks.  The Core asks for `α₀ + α₁ ≤ c_ax`; the smallness of `α₀` suffices.

It is `exists_norm_mul_inv_sub_one_le_of_transport_eq_of_stepAverage_of_norm_le` at
`β = √N α₀ L⁻²`, since `‖X‖ ≤ √N |X|` (`lem:norms`(i)), with `c_ax = c/√N`. -/
theorem exists_norm_mul_inv_sub_one_le_of_transport_eq_of_stepAverage (hr : G.IsLogRadius r)
    (hG : G.LieInput) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃S : Scales⦄ (t : RetainedGauge.TransportRule) ⦃i : ℕ⦄
      (hi : i + 1 ≤ S.k) (V₀ V : GField G (S.cellNum i)) ⦃α₀ α₁ : ℝ⦄, 0 ≤ α₀ → α₀ ≤ c →
      ∀ (ρ : Fin 4) (y₁ : Site (S.cellNum (i + 1))),
      (∀ (z : Site (S.cellNum i)) (μ ν : Fin 4), plaqCorners z μ ν ⊆ S.bondPts hi (ρ, y₁) →
        (plaqDev V₀ (z, μ, ν) : ℝ) ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹) →
      (∀ (z : Site (S.cellNum i)) (μ ν : Fin 4), plaqCorners z μ ν ⊆ S.bondPts hi (ρ, y₁) →
        (plaqDev V (z, μ, ν) : ℝ) ≤ α₀ * ((S.L : ℝ) ^ 2)⁻¹) →
      (∀ z ∈ S.bondPts hi (ρ, y₁),
        (TransportRule.ofRetained S hr hG t).transport i hi V z =
          (TransportRule.ofRetained S hr hG t).transport i hi V₀ z) →
      ‖(((stepAverage S hr i hi V ρ y₁ * (stepAverage S hr i hi V₀ ρ y₁)⁻¹ : G.carrier) : GLN) :
          Mat) - 1‖ ≤ α₁ →
      ∀ (σ : Fin 4), ∀ z ∈ S.bondPts hi (ρ, y₁), z + unit _ σ ∈ S.bondPts hi (ρ, y₁) →
        ‖(((V σ z * (V₀ σ z)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ ≤
          59 * Real.sqrt N * α₀ + α₁ := by
  obtain ⟨c, hc, H⟩ :=
    exists_norm_mul_inv_sub_one_le_of_transport_eq_of_stepAverage_of_norm_le hr hG
  have hsN : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  refine ⟨c / Real.sqrt N, by positivity,
    fun S t i hi V₀ V α₀ α₁ hα₀ hα ρ y₁ hP₀ hP htr hM σ z hz hz' ↦ ?_⟩
  have key := H S t i hi V₀ V _ (by positivity)
    (by rw [S.L_sq_mul_mul_mul_inv_L_sq]; exact (le_div_iff₀' hsN).1 hα) ρ y₁
    (norm_plaq_sub_one_le_sqrt_mul_of_plaqDev_le hP₀)
    (norm_plaq_sub_one_le_sqrt_mul_of_plaqDev_le hP) htr hM σ z hz hz'
  rwa [mul_assoc, S.L_sq_mul_mul_mul_inv_L_sq, ← mul_assoc] at key

end WilsonLoop

end CoreLean
