module

public import CoreLean.RetainedUnitLinearisingGauge
public import CoreLean.RetainedStraddlingRegularity
public import CoreLean.RegularLayers
public import CoreLean.RetainedCriticalRegularData
public import CoreLean.RetainedAdmissibleIdentity
public import CoreLean.LevelsBridge
public import CoreLean.AverageLocality

@[expose] public section

/-!
# `prop:unit-linearising`(iv): the setting of a step is a setting of the coordinates

BALABAN_CORE.tex (`950cc689bbc5`), the third statement of `prop:unit-linearising`(iv), and the proof "(iv), the step".
Plan: `SECTION10_PLAN.md`, A2, sub-steps (S1)–(S8).

* (S1) `inBc_blocks`: a site of `T^{(n)}` in `B¹(c)` lies in the block of `c₋` or of `c₊`, blocks of `T^{(n+1)}`
  (`child_mem_parent_cell`).
* (S2) `block_subset_Ω`, `blocks_near_Ω`: the block of a point of `Ω_{n+1}` lies in `Ω_{n+1}` (`Ω_eq_cells`); if an
  end of `c` lies in `Ω_{n+1}`, the blocks of both ends lie in `Ω_n` (`layer_bonds_i_two`).
-/

open Matrix Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages AxialReference LatticePaths RetainedGauge

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-! ### (S1) The blocks of the two ends -/

/-- `up (y + e_μ) = up y + Le_μ`. -/
lemma up_add_unit (S : SeqDom) {n : ℕ} (hn : n < S.k) (y : Level[S, n + 1]) (μ : Fin 4) :
    up (hS S) S.mT S.k n (y + unit _ μ) =
      up (hS S) S.mT S.k n y + fun σ => (((Pi.single (M := fun _ => ℤ) μ ((2 * hS S + 1 : ℕ) : ℤ) σ : ℤ)) : ZMod _) := by
  rw [LevelsBridge.up_add (hS S) S.mT S.k n hn]
  congr 1
  have e : unit (nn (hS S) S.mT S.k (n + 1)) μ = fun σ => (((Pi.single (M := fun _ => ℤ) μ (1 : ℤ) σ : ℤ)) : ZMod _) := by
    funext σ
    by_cases hσ : σ = μ
    · subst hσ; simp [unit]
    · simp [unit, Pi.single_eq_of_ne hσ]
  rw [e, LevelsBridge.up_intCast (hS S) S.mT S.k n hn]
  funext σ
  by_cases hσ : σ = μ
  · subst hσ; simp
  · simp [Pi.single_eq_of_ne hσ]

/-- **(S1)** A site of `T^{(n)}` in `B¹(c)`, `c = (μ, y)`, lies in the block of `y` or in that of `y + e_μ`. -/
theorem inBc_blocks (S : SeqDom) {n : ℕ} (hn : n < S.k) (y : Level[S, n + 1]) (μ : Fin 4) (z : Level[S, n])
    (hz : InBc (up (hS S) S.mT S.k n y) (hS S) μ z) :
    levelPoint S n z ∈ Δ S.L S.k S.mT (n + 1) (levelPoint S (n + 1) y) ∨
      levelPoint S n z ∈ Δ S.L S.k S.mT (n + 1) (levelPoint S (n + 1) (y + unit _ μ)) := by
  have hz' := StraightExtension.ofs_rep (up (hS S) S.mT S.k n y) (hS S) z
  rcases hz with hm | hp
  · left
    rw [← hz']
    exact RetainedGauge.child_mem_parent_cell S hn y _ hm
  · right
    set d : Fin 4 → ℤ := rep (up (hS S) S.mT S.k n y) (hS S) z - Pi.single μ ((2 * hS S + 1 : ℕ) : ℤ) with hd
    have hdM : InM (hS S) d := fun σ => by
      by_cases hσ : σ = μ
      · subst hσ
        have := (hp σ).2 rfl
        simp only [hd, Pi.sub_apply, Pi.single_eq_same]
        push_cast
        constructor <;> omega
      · have := (hp σ).1 hσ
        simp only [hd, Pi.sub_apply, Pi.single_eq_of_ne hσ, sub_zero]
        exact this
    have hzd : ofs (up (hS S) S.mT S.k n (y + unit _ μ)) d = z := by
      rw [up_add_unit S hn y μ]
      conv_rhs => rw [← hz']
      funext σ
      simp only [ofs, Pi.add_apply, hd, Pi.sub_apply]
      push_cast
      ring
    rw [← hzd]
    exact RetainedGauge.child_mem_parent_cell S hn (y + unit _ μ) d hdM

/-! ### (S2) The blocks and the domains -/

/-- The block of a point of `T^{(n+1)} ∩ Ω_{n+1}` lies in `Ω_{n+1}`. -/
lemma block_subset_Ω (S : SeqDom) {n : ℕ} (hn : n < S.k) (y : Level[S, n + 1])
    (hy : levelPoint S (n + 1) y ∈ S.Ω (n + 1)) :
    Δ S.L S.k S.mT (n + 1) (levelPoint S (n + 1) y) ⊆ S.Ω (n + 1) := by
  rw [S.Ω_eq_cells (Nat.succ_le_of_lt hn)]
  exact subset_iUnion₂_of_subset (levelPoint S (n + 1) y)
    ⟨RetainedGauge.levelPoint_mem_lattice S (Nat.succ_le_of_lt hn) y, hy⟩ subset_rfl

lemma dist_le_of_mem_Δ {S : SeqDom} {j : ℕ} {x y : Tor (ellT S.L S.mT)} (hx : x ∈ Δ S.L S.k S.mT j y) :
    dist x y ≤ sp S.L S.k j / 2 := by
  simpa [Δ, cell, Metric.mem_closedBall] using hx

/-- The two ends of a bond of `T^{(n+1)}` are within `a_{n+1}` of each other. -/
lemma dist_ends_le (S : SeqDom) {n : ℕ} (hn : n < S.k) (y : Level[S, n + 1]) (μ : Fin 4) :
    dist (levelPoint S (n + 1) y) (levelPoint S (n + 1) (y + unit _ μ)) ≤ sp S.L S.k (n + 1) := by
  rw [RetainedInteriorStraddling.levelPoint_step S (Nat.succ_le_of_lt hn)]
  have hEq : levelPoint S (n + 1) y + SequenceIndex.step S (n + 1) μ =
      S.bend (n + 1) (levelPoint S (n + 1) y) μ := by
    unfold SequenceIndex.step SeqDom.bend
    congr 1
    funext ν
    simp [Pi.single_apply]
  rw [hEq]
  exact S.dist_bend (n + 1) (levelPoint S (n + 1) y) μ

/-- **(S2)** If an end of `c = (μ, y)` lies in `Ω_{n+1}`, the blocks of both ends lie in `Ω_n`. -/
theorem blocks_near_Ω (S : SeqDom) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {n : ℕ} (hn : n < S.k)
    (y : Level[S, n + 1]) (μ : Fin 4)
    (hO : levelPoint S (n + 1) y ∈ S.Ω (n + 1) ∨ levelPoint S (n + 1) (y + unit _ μ) ∈ S.Ω (n + 1))
    {x : Tor (ellT S.L S.mT)}
    (hx : x ∈ Δ S.L S.k S.mT (n + 1) (levelPoint S (n + 1) y) ∨
      x ∈ Δ S.L S.k S.mT (n + 1) (levelPoint S (n + 1) (y + unit _ μ))) :
    x ∈ S.Ω n := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hd := dist_ends_le S hn y μ
  have hd' : dist (levelPoint S (n + 1) (y + unit _ μ)) (levelPoint S (n + 1) y) ≤ sp S.L S.k (n + 1) := by
    rw [dist_comm]; exact hd
  have key : ∀ Y₀ ∈ S.Ω (n + 1), dist x Y₀ ≤ 3 / 2 * sp S.L S.k (n + 1) → x ∈ S.Ω n := fun Y₀ hY₀ hxY => by
    have := S.layer_bonds_i_two hRM (Nat.succ_le_of_lt hn) hY₀ hxY
    simpa using this
  rcases hO with hO | hO <;> rcases hx with hx | hx
  · exact key _ hO (by linarith [dist_le_of_mem_Δ hx])
  · have ht := dist_triangle x (levelPoint S (n + 1) (y + unit _ μ)) (levelPoint S (n + 1) y)
    have hx' := dist_le_of_mem_Δ hx
    exact key _ hO (by linarith)
  · have ht := dist_triangle x (levelPoint S (n + 1) y) (levelPoint S (n + 1) (y + unit _ μ))
    have hx' := dist_le_of_mem_Δ hx
    exact key _ hO (by linarith)
  · exact key _ hO (by linarith [dist_le_of_mem_Δ hx])

/-! ### (S3) The plaquettes of `V^{(n)}` on `B¹(c)` -/

/-- **(S3)** If an end of `c = (μ, y)` lies in `Ω_{n+1}` and `U` is regular with the constant `α₀`, then `V^{(n)}` is
`G`-valued on the bonds of `B¹(c)` and its plaquettes with corners in `B¹(c)` are at most `2α₀`
(`prop:regular-averages`(ii), with `i = 0`, `j = n`, through `retained_parent_box_regular_at_scale`). -/
theorem step_box_regular [NeZero N] {G : GaugeGroup N} (S : SeqDom) (hG : G.LieInput) (U : Cfg[S]) {ε α₀ : ℝ}
    (hRegional : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε)
    (hU : RetainedGauge.RegularField S hG U α₀) (hα₀ : 0 ≤ α₀) (hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM) {n : ℕ} (hn : n < S.k) (y : Level[S, n + 1]) (μ : Fin 4)
    (hO : levelPoint S (n + 1) y ∈ S.Ω (n + 1) ∨ levelPoint S (n + 1) (y + unit _ μ) ∈ S.Ω (n + 1)) :
    RetainedInteriorStraddling.LocalGaugeField G
        (RetainedAxialSmallness.twoBlocks (up (hS S) S.mT S.k n y) (hS S) μ) (averaged S U n) ∧
      BlockHolonomies.PlaqBoundHS (averaged S U n)
        (RetainedAxialSmallness.twoBlocks (up (hS S) S.mT S.k n y) (hS S) μ) (2 * α₀) := by
  have hsp := Lattices.sp_pos (k := S.k) S.Lpos (n + 1)
  have hLocal : ∀ v, RelativeAverage.Rg (hS S) (n + 1) μ 0 v →
      S.ef (RetainedStraddlingRegularity.parentRegionSite S n y v) ∈ S.Ω n := fun v hv => by
    have hDist := RetainedStraddlingRegularity.parentRegionSite_distance S hn μ y v hv
    rcases hO with hO | hO
    · have := S.layer_bonds_i_four hRM (Nat.succ_le_of_lt hn) hO (by linarith)
      simpa using this
    · have hd := dist_ends_le S hn y μ
      have ht := dist_triangle (S.ef (RetainedStraddlingRegularity.parentRegionSite S n y v))
        (levelPoint S (n + 1) y) (levelPoint S (n + 1) (y + unit _ μ))
      have := S.layer_bonds_i_four hRM (Nat.succ_le_of_lt hn) hO (by linarith)
      simpa using this
  have H := RetainedStraddlingRegularity.retained_parent_box_regular_at_scale S hG U hRegional hU hα₀ hαε hn y μ
    (d := n) le_rfl hn.le hLocal
  simpa only [Nat.sub_self, pow_zero, mul_one] using H

/-! ### (S4) A global gauge field which agrees with `V^{(n)}` on `B¹(c)` -/

section Ext

variable {n : ℕ} [NeZero n]

open Classical in
/-- `V` where its value lies in `G`, `1` elsewhere: a gauge field which agrees with `V` wherever `V` is `G`-valued. -/
def gExt (G : GaugeGroup N) (V : Config N n) : Config N n := fun ν x => if V ν x ∈ G.carrier then V ν x else 1

lemma gExt_isG (G : GaugeGroup N) (V : Config N n) : LatticeKappa.IsGField G (gExt G V) := fun ν x => by
  unfold gExt
  split_ifs with hx
  · exact hx
  · exact G.carrier.one_mem

lemma gExt_eq {G : GaugeGroup N} {V : Config N n} {ν : Fin 4} {x : Site n} (hx : V ν x ∈ G.carrier) :
    gExt G V ν x = V ν x := by
  unfold gExt; rw [if_pos hx]

lemma localGauge_pos {G : GaugeGroup N} {B : Set (Site n)} {V : Config N n}
    (hL : RetainedInteriorStraddling.LocalGaugeField G B V) {ν : Fin 4} {x : Site n} (hx : x ∈ B)
    (hx' : x + unit n ν ∈ B) : V ν x ∈ G.carrier := by
  have := hL ⟨x, ν, true⟩ hx (by simpa [Bond.plus] using hx')
  simpa [Config.val] using this

lemma mem_twoBlocks {y z : Site n} {h : ℕ} {μ : Fin 4} (hz : InBc y h μ z) :
    z ∈ RetainedAxialSmallness.twoBlocks y h μ :=
  ⟨rep y h z, inBox_rep hz, (StraightExtension.ofs_rep y h z).symm⟩

/-- **The `G`-valued extension has the plaquettes of the field where the field is `G`-valued**: if
`V` is `G`-valued on the bonds with both ends in a region `R` and its plaquettes with corners in `R`
are at most `α`, so are those of `gExt G V`, which agrees with `V` on these bonds. -/
theorem plaqBoundHS_gExt {G : GaugeGroup N} {V : Config N n} {R : Set (Site n)} {α : ℝ}
    (hL : RetainedInteriorStraddling.LocalGaugeField G R V)
    (hP : BlockHolonomies.PlaqBoundHS V R α) : BlockHolonomies.PlaqBoundHS (gExt G V) R α := by
  intro μ' ν x ⟨m1, m2, m3, m4⟩
  have m4' : x + unit n ν + unit n μ' ∈ R := by rwa [add_right_comm]
  rw [SmallPlaquettes.plaq_congr (gExt G V) V μ' ν x (gExt_eq (localGauge_pos hL m1 m2))
    (gExt_eq (localGauge_pos hL m2 m4)) (gExt_eq (localGauge_pos hL m3 m4'))
    (gExt_eq (localGauge_pos hL m1 m3))]
  exact hP μ' ν x ⟨m1, m2, m3, m4⟩

/-- **(S4)** The plaquettes of `gExt V` with corners in `B¹(c)` are those of `V`. -/
theorem gExt_plaquettes {G : GaugeGroup N} {V : Config N n} {y : Site n} {h : ℕ} {μ : Fin 4} {α : ℝ}
    (hL : RetainedInteriorStraddling.LocalGaugeField G (RetainedAxialSmallness.twoBlocks y h μ) V)
    (hP : BlockHolonomies.PlaqBoundHS V (RetainedAxialSmallness.twoBlocks y h μ) α) :
    ∀ μ' ν x, PlaqIn {z | InBc y h μ z} μ' ν x →
      hs (((plaq (gExt G V) μ' ν x : GLN) : Mat) - 1) ≤ α :=
  fun μ' ν x ⟨h1, h2, h3, h4⟩ => plaqBoundHS_gExt hL hP μ' ν x
    ⟨mem_twoBlocks h1, mem_twoBlocks h2, mem_twoBlocks h3, mem_twoBlocks h4⟩

/-- The bonds of the straight segment `seg ρ true z k`. -/
lemma mem_seg_true {ρ : Fin 4} : ∀ (k : ℕ) (z : Site n) (t : Bond n), t ∈ seg ρ true z k →
    ∃ i : ℕ, i < k ∧ t = ⟨ofs z (Pi.single ρ (i : ℤ)), ρ, true⟩
  | 0, _, t, ht => by simp [seg] at ht
  | k + 1, z, t, ht => by
    simp only [seg, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact ⟨0, by omega, by simp [ofs_zero]⟩
    · obtain ⟨i, hi, rfl⟩ := mem_seg_true k _ t ht
      refine ⟨i + 1, by omega, ?_⟩
      have e : z + dvec ρ true = ofs z (Pi.single ρ 1) := by
        have := RegularAverages.ofs1 z 0 ρ
        rw [zero_add, ofs_zero] at this
        rw [this]; simp [dvec]
      rw [e, ofs_ofs, ← Pi.single_add]
      push_cast
      rw [add_comm (1 : ℤ)]

/-- **`u_c(z_c) = V(γ_c)`**: along the segment from `c₋` to `z_c` the field `gExt V` is `V`. -/
theorem gExt_hol_segZ {G : GaugeGroup N} {V : Config N n} {y : Site n} {h : ℕ} {μ : Fin 4}
    (hL : RetainedInteriorStraddling.LocalGaugeField G (RetainedAxialSmallness.twoBlocks y h μ) V) :
    (gExt G V).hol (segZ μ y h) = V.hol (segZ μ y h) := by
  have hs : segZ μ y (h : ℤ) = seg μ true y h := by
    simp [segZ]
  rw [hs]
  refine StraightExtension.hol_congr_of _ fun t ht => ?_
  obtain ⟨i, hi, rfl⟩ := mem_seg_true h y t ht
  have hbox : ∀ j : ℕ, j ≤ h → ofs y (Pi.single μ (j : ℤ)) ∈ RetainedAxialSmallness.twoBlocks y h μ := fun j hj =>
    ⟨Pi.single μ (j : ℤ), fun σ => by
      by_cases hσ : σ = μ
      · subst hσ; simp only [loB, hiB, Pi.single_eq_same, if_true]; constructor <;> omega
      · simp only [loB, hiB, Pi.single_eq_of_ne hσ, if_neg hσ]; constructor <;> omega, rfl⟩
  have hplus : ofs y (Pi.single μ (i : ℤ)) + unit n μ = ofs y (Pi.single μ ((i + 1 : ℕ) : ℤ)) := by
    rw [← RegularAverages.ofs1, ← Pi.single_add]; push_cast; rfl
  have hG := localGauge_pos hL (hbox i hi.le) (by rw [hplus]; exact hbox (i + 1) hi)
  simp only [Config.val, if_true]
  exact gExt_eq hG

end Ext

/-! ### (S5) The hypothesis of `lem:unit-average-bond` for `V^{(n)}` -/

/-- **(S5)** The hypothesis of `lem:unit-average-bond` for `gExt V` gives it for `V` when `V` is `G`-valued on the
bonds of `B¹(c)`: the gauge values on these bonds read `V` only there. -/
theorem bondHyp_of_gExt {G : GaugeGroup N} {rM : ℝ} {n : ℕ} [NeZero n] {V : Config N n} {y : Site n} {h : ℕ}
    {μ : Fin 4} {u : Site n → GLN} {A : Form1 N n}
    (hL : RetainedInteriorStraddling.LocalGaugeField G (RetainedAxialSmallness.twoBlocks y h μ) V)
    (H : BondHyp G h rM y μ (gExt G V) u A) : BondHyp G h rM y μ V u A := by
  refine ⟨H.hn, H.u_G, H.u0, H.A_lieC, H.A_small, fun ν z hb => ?_⟩
  have e : (V.gauge u) ν z = ((gExt G V).gauge u) ν z := by
    simp only [Config.gauge, gExt_eq (localGauge_pos hL (mem_twoBlocks hb.1) (mem_twoBlocks hb.2))]
  rw [e]
  exact H.gauge ν z hb

/-! ### (S6) The central bond lies in `𝖻(𝒪)` -/

/-- The end `y + a_n e_ν` of the bond `(ν, z)` of `T^{(n)}` is the level point of `z + e_ν`. -/
lemma bend_levelPoint (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (z : Level[S, n]) (ν : Fin 4) :
    levelPoint S n z + SequenceIndex.step S n ν = levelPoint S n (z + unit _ ν) :=
  (RetainedInteriorStraddling.levelPoint_step S hn z ν).symm

/-- **(S6)** For `c ∈ 𝖼(𝒪)` the central bond `b₀(c)` lies in `𝖻(𝒪)`: its end in the block of the end of `c` in `𝒪`
lies in `𝒪`, a union of blocks. -/
theorem central_mem_bO (S : SeqDom) {n : ℕ} (hn : n < S.k) (c : Fin 4 × Level[S, n + 1]) (hc : c ∈ cO S n) :
    centralBond S n c ∈ bO S n := by
  obtain ⟨μ, y⟩ := c
  rcases hc with hc | hc
  · left
    have hm : InM (hS S) (Pi.single μ (hS S : ℤ)) := fun σ => by
      by_cases hσ : σ = μ
      · subst hσ; simp
      · simp [Pi.single_eq_of_ne hσ]
    exact block_subset_Ω S hn y hc (RetainedGauge.child_mem_parent_cell S hn y _ hm)
  · right
    have hm : InM (hS S) (Pi.single μ (-(hS S : ℤ))) := fun σ => by
      by_cases hσ : σ = μ
      · subst hσ; simp
      · simp [Pi.single_eq_of_ne hσ]
    have e : ofs (up (hS S) S.mT S.k n (y + unit _ μ)) (Pi.single μ (-(hS S : ℤ))) =
        (centralBond S n (μ, y)).2 + unit _ (centralBond S n (μ, y)).1 := by
      rw [up_add_unit S hn y μ]
      funext σ
      simp only [centralBond, cb, cm, bZero, ofs, unit, Pi.add_apply]
      by_cases hσ : σ = μ
      · subst hσ; simp only [Pi.single_eq_same]; push_cast; ring
      · simp only [Pi.single_eq_of_ne hσ]; push_cast; ring
    have hmem := RetainedGauge.child_mem_parent_cell S hn (y + unit _ μ) _ hm
    rw [e] at hmem
    exact block_subset_Ω S hn (y + unit _ μ) hc hmem

/-! ### (S7) The fixed field is the data -/

/-- **(S7)** A bond of `T^{(n)}` with both ends in `B¹(c)`, `c ∈ 𝖼(𝒪)`, which is not in `𝖻(𝒪)`, is a bond of the layer
`Γ_n`, at which `V^{(n)} = M^n(U)` equals the data. -/
theorem fixed_layer (S : SeqDom) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {n : ℕ} (hn : n < S.k) (U : Cfg[S])
    (c : Fin 4 × Level[S, n + 1]) (hc : c ∈ cO S n) {ν : Fin 4} {z : Level[S, n]}
    (hb : BondBc (up (hS S) S.mT S.k n c.2) (hS S) c.1 ν z) (hz : (ν, z) ∉ bO S n) :
    SequenceIndex.IsLayerBond S (n, levelPoint S n z, ν) ∧
      layerConfig S (layerData S U) n ν z = averaged S U n ν z := by
  have hO : levelPoint S (n + 1) c.2 ∈ S.Ω (n + 1) ∨
      levelPoint S (n + 1) (c.2 + unit _ c.1) ∈ S.Ω (n + 1) := hc
  have h1 := blocks_near_Ω S hRM hn c.2 c.1 hO (inBc_blocks S hn c.2 c.1 z hb.1)
  simp only [bO, Set.mem_setOf_eq, not_or] at hz
  have hL : SequenceIndex.IsLayerBond S (n, levelPoint S n z, ν) := by
    refine ⟨hn.le, RetainedGauge.levelPoint_mem_lattice S hn.le z, Or.inl h1, hz.1, ?_⟩
    show levelPoint S n z + SequenceIndex.step S n ν ∉ S.Ω (n + 1)
    rw [bend_levelPoint S hn.le]
    exact hz.2
  exact ⟨hL, RetainedVariational.criticalRegular_layer_read S U ν z hL⟩

/-! ### (S8) The setting of a step -/

/-- The property of the axial gauge at a bond (`unit_axial_gauge`) with the radius `rA`. -/
def AxialGaugeAt (G : GaugeGroup N) (rA : ℝ) : Prop :=
  ∀ {n : ℕ} [NeZero n] {h : ℕ} (V : Config N n), LatticeKappa.IsGField G V → ∀ (y : Site n) (μ : Fin 4)
    (α : ℝ), 4 * h + 4 ≤ n → 0 ≤ α →
    (∀ μ' ν x, PlaqIn {z | InBc y h μ z} μ' ν x → hs (((plaq V μ' ν x : GLN) : Mat) - 1) ≤ α) →
    Real.sqrt N * (3 * Lr h) * α ≤ rA →
    ∃ A : Form1 N n,
      (∀ ν z, BondBc y h μ ν z → A ν z ∈ G.lie ∧ ‖A ν z‖ ≤ Real.pi / 2 * (Real.sqrt N * (3 * Lr h) * α) ∧
        (V.gauge (axialU V y h)) ν z = expU (Complex.I • A ν z)) ∧
      (∀ z, InBc y h μ z → axialU V y h z ∈ G.carrier) ∧ axialU V y h y = 1 ∧
      axialU V y h (zc y μ h) = V.hol (segZ μ y h)

lemma exists_axialGaugeAt (G : GaugeGroup N) (hGc : IsClosed G.mats) : ∃ rA : ℝ, 0 < rA ∧ AxialGaugeAt G rA :=
  unit_axial_gauge G hGc

lemma four_h_le_nn (S : SeqDom) {n : ℕ} (hn : n < S.k) : 4 * hS S + 4 ≤ nn (hS S) S.mT S.k n := by
  have hh : 1 ≤ hS S := by have := S.three_le_L; have := L_eq S; omega
  rw [nn_succ (hS S) S.mT S.k n hn]
  have := nn_succ_ge (h := hS S) (m := S.mT) (k := S.k) (j := n) hh S.one_le_mT
  nlinarith

/-- The data of `lem:unit-average-bond` at one bond `c ∈ 𝖼(𝒪)` of a step, with the transformation
`u_c = axialU (gExt V^{(n)}) c₋`, the form `A_c` with values in `𝔤` on the bonds of `B¹(c)` (the
axial gauge of a gauge field), and `u_c(z_c) = V^{(n)}(γ_c)`. -/
theorem step_bond_data [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (U : Cfg[S]) {α₀ rA rM : ℝ}
    (hax : AxialGaugeAt G rA) (hU : RetainedStraddlingRegularity.ParentAveragingChart S G U α₀) (hα₀ : 0 ≤ α₀)
    (hαA : Real.sqrt N * (3 * Lr (hS S)) * (2 * α₀) ≤ rA)
    (hαr : 224 * Real.sqrt N * Lr (hS S) ^ 4 * (2 * α₀) ≤ r0 (hS S) rM ^ 2)
    {n : ℕ} (hn : n < S.k) (c : Fin 4 × Level[S, n + 1]) (hc : c ∈ cO S n) :
    ∃ A : Form1 N (nn (hS S) S.mT S.k n),
      BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 (averaged S U n)
        (axialU (gExt G (averaged S U n)) (cm (hS S) S.mT S.k n c) (hS S)) A ∧
      (∀ ν z, BondBc (cm (hS S) S.mT S.k n c) (hS S) c.1 ν z → A ν z ∈ G.lie) ∧
      axialU (gExt G (averaged S U n)) (cm (hS S) S.mT S.k n c) (hS S) (zc (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
        (averaged S U n).hol (segZ c.1 (cm (hS S) S.mT S.k n c) (hS S)) := by
  obtain ⟨-, hL, hP⟩ := hU.endpoints hn c.2 c.1 hc
  have hP' := gExt_plaquettes (G := G) hL hP
  obtain ⟨A, hA, hu, hu0, hzc⟩ := hax (gExt G (averaged S U n)) (gExt_isG G _) (cm (hS S) S.mT S.k n c) c.1
    (2 * α₀) (four_h_le_nn S hn) (by linarith) hP' hαA
  have H := unit_bondHyp_of_plaquettes (rM := rM) (four_h_le_nn S hn |>.trans' (by omega)) (by linarith) hαr hA hu hu0
  exact ⟨A, bondHyp_of_gExt hL H, fun ν z hb => (hA ν z hb).1, hzc.trans (gExt_hol_segZ hL)⟩

/-- **The data of `lem:unit-average-bond` at the bonds of a step, for a field which is regular on a support**
with the points within `3a₁` of `Ω₁`. For a
closed gauge group `G`, `h ≥ 1` (`L = 2h + 1`), and `r_M > 0`, there is `α_ul > 0`, depending on
`L`, `G`, and `r_M`, with `α_ul ≤ r₀²/(224√NL⁴)`, such that, for a step (`IsStepSequence`, the
block size `M ≥ M_c ≥ L`) and a configuration `U` regular with a constant `0 ≤ α₀`,
`2α₀ ≤ α_ul`, every bond `c ∈ 𝖼(𝒪)` carries the data of `lem:unit-average-bond` for
`V^{(n)} = M^n(U)` at the radius `r_M` (`step_bond_data`): the transformation
`u_c = axialU (gExt V^{(n)}) c₋`, a form `A_c` with values in `𝔤` on the bonds of `B¹(c)`, and
`u_c(z_c) = V^{(n)}(γ_c)`. -/
theorem exists_step_bond_data_of_support [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) (rM : ℝ) (hrM : 0 < rM) :
    ∃ αul : ℝ, 0 < αul ∧ αul ≤ r0 h rM ^ 2 / (224 * Real.sqrt N * Lr h ^ 4) ∧
      ∀ (S : SeqDom), hS S = h → ∀ {n Mc : ℕ}, RetainedUnit.IsStepSequence S n Mc → S.L ≤ Mc →
        ∀ {W : Set (Site (SequenceAverages.N0 S))}, (∀ x, ∀ y ∈ S.Ω 1, dist (S.ef x) y ≤ 3 * sp S.L S.k 1 → x ∈ W) →
        ∀ (U : Cfg[S]) {α₀ : ℝ}, LatticeKappa.IsGField G U → WalkLocal.RetainedBaseFieldBounds (S := S) hG W U α₀ →
        0 ≤ α₀ → 2 * α₀ ≤ αul →
        ∀ c ∈ cO S n, ∃ A : Form1 N (nn (hS S) S.mT S.k n),
          BondHyp G (hS S) rM (cm (hS S) S.mT S.k n c) c.1 (averaged S U n)
            (axialU (gExt G (averaged S U n)) (cm (hS S) S.mT S.k n c) (hS S)) A ∧
          (∀ ν z, BondBc (cm (hS S) S.mT S.k n c) (hS S) c.1 ν z → A ν z ∈ G.lie) ∧
          axialU (gExt G (averaged S U n)) (cm (hS S) S.mT S.k n c) (hS S)
              (zc (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
            (averaged S U n).hol (segZ c.1 (cm (hS S) S.mT S.k n c) (hS S)) := by
  obtain ⟨rA, hrA, hax⟩ := exists_axialGaugeAt G hGc
  obtain ⟨ε, hε, hReg⟩ :=
    RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc h hh
  have hL := Lr_pos h
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  have hr0 := r0_pos (h := h) hrM
  set αul : ℝ := min (min (ε / Lr h ^ 2) (rA / (3 * Real.sqrt N * Lr h)))
    (r0 h rM ^ 2 / (224 * Real.sqrt N * Lr h ^ 4)) with hαul
  have h1 : αul ≤ ε / Lr h ^ 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : αul ≤ rA / (3 * Real.sqrt N * Lr h) := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : αul ≤ r0 h rM ^ 2 / (224 * Real.sqrt N * Lr h ^ 4) := min_le_right _ _
  refine ⟨αul, lt_min (lt_min (by positivity) (by positivity)) (by positivity), h3, ?_⟩
  intro S hSh n Mc hstep hLMc W hW U α₀ hUG hU hα₀0 h2α
  -- the constants at this step
  have hLS : Lr (hS S) = Lr h := by rw [hSh]
  have hLL : (S.L : ℝ) = Lr h := by rw [← hLS]; simp only [Lr]; exact_mod_cast L_eq S
  have hRegS : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε := by
    rw [hSh]; exact hReg
  have hαε : (S.L : ℝ) ^ 2 * α₀ ≤ ε := by
    rw [hLL]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < Lr h ^ 2)).1 (h2α.trans h1)
    nlinarith
  have hαA : Real.sqrt N * (3 * Lr (hS S)) * (2 * α₀) ≤ rA := by
    rw [hLS]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * Real.sqrt N * Lr h)).1 (h2α.trans h2)
    nlinarith
  have hαr : 224 * Real.sqrt N * Lr (hS S) ^ 4 * (2 * α₀) ≤ r0 (hS S) rM ^ 2 := by
    rw [hLS, hSh]
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 224 * Real.sqrt N * Lr h ^ 4)).1 (h2α.trans h3)
    nlinarith
  exact fun c hc => step_bond_data hG S U hax (RetainedVariational.parentChart_of_support hG hW hRegS hUG hU hα₀0 hαε
    (hstep.four_mul_L_le hLMc)) hα₀0 hαA hαr hstep.lt_k c hc

/-- **`prop:unit-linearising`(iv), the step, for a field which is regular on a support** with the points within
`3a₁` of `Ω₁`. For a closed gauge group
`G`, `h ≥ 1` (`L = 2h + 1`), and `r_M > 0`, there is `α_ul > 0`, depending on `L`, `G`, and `r_M`,
with `α_ul ≤ r₀²/(224√NL⁴)`, such that, for a step (`IsStepSequence`, the block size
`M ≥ M_c ≥ L`), a configuration `U` regular with a constant `0 ≤ α₀`, `2α₀ ≤ α_ul`, and its data
`V = layerData U` on the layer bonds, `G`-valued, the sets `𝖻(𝒪)` and `𝖼(𝒪)`, the data on the
bonds of the layer `Γ_n` as the fixed field, and `V^{(n)} = M^n(U)` form a setting of the
coordinates of the order `n`, with `u_c(z_c) = V^{(n)}(γ_c)`.

The proof of the Core uses of the setting of a step (`def:step-setting`(iii)) only that the
minimal configuration `U_{n+1}` lies in `𝔘(B₃ε₁)` (`thm:minimiser`(i)) and has the data `V`; this
is the statement for such a field, and `retained_unit_linearising_step` its case at the data of a
step.  The data at the bonds of `𝖼(𝒪)` are those of `exists_step_bond_data_of_support`. -/
theorem retained_unit_linearising_step_of_support [NeZero N] (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) (rM : ℝ) (hrM : 0 < rM) :
    ∃ αul : ℝ, 0 < αul ∧ αul ≤ r0 h rM ^ 2 / (224 * Real.sqrt N * Lr h ^ 4) ∧
      ∀ (S : SeqDom), hS S = h → ∀ {n Mc : ℕ}, RetainedUnit.IsStepSequence S n Mc → S.L ≤ Mc →
        ∀ {W : Set (Site (SequenceAverages.N0 S))}, (∀ x, ∀ y ∈ S.Ω 1, dist (S.ef x) y ≤ 3 * sp S.L S.k 1 → x ∈ W) →
        ∀ (U : Cfg[S]) {α₀ : ℝ}, LatticeKappa.IsGField G U → WalkLocal.RetainedBaseFieldBounds (S := S) hG W U α₀ →
        0 ≤ α₀ → 2 * α₀ ≤ αul →
        ∀ V : LBond S → GLN, (∀ c, V c ∈ G.carrier) → layerData S U = V →
        ∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
          (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bO S n) ∧
          σ.Vref = averaged S U n ∧ σ.fixed = layerConfig S V n ∧
          ∀ c ∈ σ.cset, σ.u c (zc (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
            (averaged S U n).hol (segZ c.1 (cm (hS S) S.mT S.k n c) (hS S)) := by
  obtain ⟨αul, hαul, h3, H⟩ := exists_step_bond_data_of_support G hGc hG h hh rM hrM
  refine ⟨αul, hαul, h3, ?_⟩
  intro S hSh n Mc hstep hLMc W hW U α₀ hUG hU hα₀0 h2α V hV_G hdata
  have hRM2 : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    have := hstep.four_mul_L_le hLMc
    omega
  have hn := hstep.lt_k
  -- the data at the bonds of `𝖼(𝒪)`
  choose! Af hAf using H S hSh hstep hLMc hW U hUG hU hα₀0 h2α
  have hcm : ∀ c, c ∈ (Set.toFinite (cO S n)).toFinset ↔ c ∈ cO S n :=
    fun c => Set.Finite.mem_toFinset _
  have hbm : ∀ b, b ∈ (Set.toFinite (bO S n)).toFinset ↔ b ∈ bO S n :=
    fun b => Set.Finite.mem_toFinset _
  refine ⟨{ cset := (Set.toFinite (cO S n)).toFinset
            bset := (Set.toFinite (bO S n)).toFinset
            central_mem := fun c hc => (hbm _).2 (central_mem_bO S hn c ((hcm c).1 hc))
            fixed := layerConfig S V n
            fixed_G := fun b _ => by
              by_cases hq : SequenceIndex.IsLayerBond S (n, levelPoint S n b.2, b.1)
              · have e : layerConfig S V n b.1 b.2 = V ⟨_, hq⟩ := by simp [layerConfig, hq]
                rw [e]; exact hV_G _
              · have e : layerConfig S V n b.1 b.2 = 1 := by simp [layerConfig, hq]
                rw [e]; exact G.carrier.one_mem
            Vref := averaged S U n
            Vref_fixed := fun b hb => by
              obtain ⟨hnb, c, hc, hbond⟩ := hb
              have := (fixed_layer S hRM2 hn U c ((hcm c).1 hc) hbond
                (fun h' => hnb ((hbm _).2 h'))).2
              rw [hdata] at this
              exact this.symm
            u := fun c => axialU (gExt G (averaged S U n)) (cm (hS S) S.mT S.k n c) (hS S)
            A := Af
            u_G := fun c hc => (hAf c ((hcm c).1 hc)).1.u_G
            u_cm := fun c hc => (hAf c ((hcm c).1 hc)).1.u0
            A_lieC := fun c hc => (hAf c ((hcm c).1 hc)).1.A_lieC
            A_small := fun c hc => by
              have := (hAf c ((hcm c).1 hc)).1.A_small
              rwa [Lr_eq_real] at this
            gauge_eq := fun c hc => (hAf c ((hcm c).1 hc)).1.gauge }, hcm, hbm, rfl, rfl,
    fun c hc => (hAf c ((hcm c).1 hc)).2.2⟩

/-- **`prop:unit-linearising`(iv), the step.** For a closed gauge group `G`, `h ≥ 1`
(`L = 2h + 1`), and `r_M > 0`, there is `α_ul > 0`, depending on `L`, `G`, and `r_M`, with
`α_ul ≤ r₀²/(224√NL⁴)`, such that, for a step (`IsStepSequence`, the block size `M ≥ M_c ≥ L`)
and step data with `B₃ ≥ 1` and `2B₃a^v₁ ≤ α_ul`, the sets `𝖻(𝒪)` and `𝖼(𝒪)`, the data on the
bonds of the layer `Γ_n` as the fixed field, and `V^{(n)}` form a setting of the coordinates of the
order `n`, with `u_c(z_c) = V^{(n)}(γ_c)`.

The case of `retained_unit_linearising_step_of_support` at the minimal configuration
`U_{n+1}` of the step, which lies in `𝔘(B₃ε₁)` with `2B₃ε₁ ≤ 2B₃a^v₁` (from `4B₃ε₁ ≤ a^v₁`) and
has the data `V`. -/
theorem retained_unit_linearising_step [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) (rM : ℝ) (hrM : 0 < rM) :
    ∃ αul : ℝ, 0 < αul ∧ αul ≤ r0 h rM ^ 2 / (224 * Real.sqrt N * Lr h ^ 4) ∧
      ∀ (S : SeqDom), hS S = h → ∀ {n Mc : ℕ} {aV0 aV1 B₃ εBF : ℝ},
        RetainedUnit.IsStepSequence S n Mc → S.L ≤ Mc → 1 ≤ B₃ → 2 * B₃ * aV1 ≤ αul →
        ∀ D : RetainedUnit.StepData hG S aV0 aV1 B₃ εBF,
        ∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
          (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bO S n) ∧
          σ.Vref = D.Vn n ∧ σ.fixed = layerConfig S D.V n ∧
          ∀ c ∈ σ.cset, σ.u c (zc (cm (hS S) S.mT S.k n c) c.1 (hS S)) =
            (D.Vn n).hol (segZ c.1 (cm (hS S) S.mT S.k n c) (hS S)) := by
  obtain ⟨αul, hαul, h3, H⟩ := retained_unit_linearising_step_of_support G hGc hG h hh rM hrM
  refine ⟨αul, hαul, h3, fun S hSh n Mc aV0 aV1 B₃ εBF hstep hLMc hB3 hαB D => ?_⟩
  have hε1 := D.ε₁_nonneg
  have hε1a : D.ε₁ ≤ aV1 := by nlinarith [D.ε₁_small]
  have h2α : 2 * (B₃ * D.ε₁) ≤ αul := by
    have : B₃ * D.ε₁ ≤ B₃ * aV1 := mul_le_mul_of_nonneg_left hε1a (by linarith)
    linarith
  exact H S hSh hstep hLMc (W := Set.univ) (fun _ _ _ _ => Set.mem_univ _) D.U D.U_G D.field_bounds (by positivity) h2α
    D.V D.V_G D.minimal.1.2

end RetainedUnit
end CoreLean

end
